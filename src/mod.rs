#![allow(unreachable_pub)]
//! Beasley. The public protocol lives in protocol.rs. Proving and verification
//! share statement parsing, the QFRS projection and the fixed GKR schedule.
pub mod benchmark;
mod encoding;
mod gkr;
mod keccak;
mod layout;
mod packing;
mod params;
mod projection;
pub mod protocol;
mod ring;
mod sampler;
mod tree;
mod wire;
pub use crate::runtime::v2::proto::polygero::PolygeroConfig;
use layout::{Role, ALL_STATE_BITS, CHI_ROUNDS, INPUT_BITS, STATE_BITS};
use params::T;
use projection::Column;

use super::{
    context::prepare_parameter,
    joint::JointParam,
    packing_commitment::{CommitmentStatement, PackingCommitment, PackingLayout},
};
use crate::runtime::{
    algebra::{
        gf2_128::{Gf2_128 as E, Gf2_128Field as F},
        packing::binary::Binary128Extension,
        range_interpolation::BinaryInterpolatorFactory,
    },
    random::SecureRandomEngine,
    v2::{
        dual_packing::generic::{Affine, SourceClaim},
        polygero::PolygeroLinearTerm,
        proto::{
            dual_packing::PackingProof,
            polygero::{FieldProof, JointPolygeroProof, PolygeroCommitment, PolygeroGeometry},
            tags::Tag,
            witness_selection::FingerprintResponse,
            Digest,
        },
        transcript::{
            Encoder, Header, Message, ProverMessage, Statement, Transcript, TranscriptRef,
            ZkStatement,
        },
        witness_selection::Field,
    },
};
use std::time::Instant;
type Res<T> = Result<T, String>;

impl Role {
    fn validate(self, p: &[u8]) -> Res<()> {
        if p.len()
            != 32 + params::REQ + usize::from(self == Role::Server) * (params::C2 + params::RESP)
        {
            return Err("unexpected statement length".into());
        }
        Ok(())
    }
}
pub fn random(len: usize) -> Vec<u8> {
    let mut s = vec![0; len];
    getrandom::fill(&mut s).expect("OS randomness unavailable");
    s
}

pub fn xof(data: &[u8], len: usize) -> Vec<u8> {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    let mut h = sha3::Shake256::default();
    h.update(data);
    let mut s = vec![0; len];
    h.finalize_xof().read(&mut s);
    s
}

#[inline(always)]
pub fn mul(a: u128, b: u128) -> u128 {
    crate::runtime::algebra::arch::gf2_128_mul(E::from(a), E::from(b)).to_u128()
}

fn bits(b: &[u8]) -> impl Iterator<Item = u8> + '_ {
    b.iter().flat_map(|v| (0..8).map(move |j| (v >> j) & 1))
}

fn session(statement: &[u8], role: Role) -> Transcript {
    struct Instance<'a>(ZkStatement<'a>, Role);
    impl<'a> Statement for Instance<'a> {
        type Identity = ZkStatement<'a>;
        fn identity(&self) -> &Self::Identity {
            &self.0
        }

        fn write(&self, h: &mut Header<'_>) {
            super::write_joint_geometry(h, self.1.config());
        }
    }
    let mut ctx = b"Beasley/v1/one-round/SHAKE256/CauchyMds/PackedJoint/Polygero50".to_vec();
    ctx.push(params::M as u8);
    ctx.push(params::ALIGNED as u8);
    for v in [role as usize, role.bits(), role.pads(), role.messages()] {
        ctx.extend_from_slice(&(v as u64).to_le_bytes());
    }
    ctx.extend_from_slice(statement);
    Transcript::new(&Instance(ZkStatement { context: &ctx }, role))
}

// One GF element per frontend message. Context and the fixed replay schedule
// distinguish the top, coefficient, cross, claim and masked carry slots.
struct Element<'a>(&'a F, E);
impl Message for Element<'_> {
    const TAG: Tag = Tag::SumcheckCross;
    fn encode(&self, e: &mut Encoder<'_>) {
        e.elements(self.0, std::slice::from_ref(&self.1))
    }
}

impl ProverMessage for Element<'_> {}
type Body = (FieldProof<E>, ());
struct Parsed {
    root: PolygeroCommitment,
    fingerprints: FingerprintResponse<E>,
    front: Vec<u128>,
    packing: PackingProof<E>,
    opening: JointPolygeroProof<Body>,
}

/// Optional process startup hook. Only immutable public parameters are warmed.
pub fn prewarm_backend() -> Res<()> {
    packing::setup(Role::Client)?;
    packing::setup(Role::Server)?;
    Ok(())
}

/// Prover-local buffers. The verifier never constructs a Secret.
struct Secret {
    // 24 packed pre-chi layers, each batched across all SHAKE permutations.
    trace: Vec<Vec<[u64; 25]>>,
    // Committed witness, including complete states and carry pads.
    data: Vec<u8>,
    pads: Vec<u128>,
}

fn secret(role: Role, trace: Vec<Vec<[u64; 25]>>, mut data: Vec<u8>) -> Res<Secret> {
    if data.len() != role.otp() {
        return Err("witness shape mismatch".into());
    }
    let count = role.bits() - role.otp();
    data.extend(bits(&random(count.div_ceil(8))).take(count));
    Ok(Secret {
        trace,
        data,
        pads: gkr::sample_pads(role),
    })
}

/// Internal stage times. The benchmark times whole role commands separately.
#[derive(Debug, Default)]
pub struct Timings {
    pub prepare_ms: f64,
    pub commit_ms: f64,
    pub keccak_ms: f64,
    pub project_ms: f64,
    pub tree_ms: f64,
    pub backend_ms: f64,
}

fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.
}

/// Commit before projection challenges. The reductions share one opening.
/// Seal the full canonical body before producing the compact transport.
fn prove_core(
    public: &[u8],
    role: Role,
    secret: &Secret,
    matrices: protocol::Matrices<'_>,
) -> Res<(Vec<u8>, Timings)> {
    role.validate(public)?;
    let mut tm = Timings::default();
    let now = Instant::now();
    let backend = packing::setup(role)?;
    let f = backend.parameters.field();
    let d = BinaryInterpolatorFactory::full_field(f);
    let param = prepare_parameter(backend.layout.witness_count, role.config(), &d)?;
    let geom = param.geometry().clone();
    let field = Field::new(param, &d)?;
    let joint = JointParam::new((field, ()))?;
    let mut rng = SecureRandomEngine::new();
    let inputs =
        backend.prepare_inputs(&secret.data.iter().map(|&x| x != 0).collect::<Vec<_>>())?;
    let (state, witness) = backend.prepare(
        inputs,
        secret.pads.iter().map(|&p| E::from(p)).collect(),
        &mut rng,
    );
    let (mut prover, root, (fingerprints, ())) =
        joint.commit((witness, ()), session(public, role), &mut rng)?;
    tm.commit_ms = ms(now);
    let (claim, front) = gkr::run(
        f,
        prover.bound(&()).transcript(),
        public,
        role,
        Some(secret),
        &[],
        &mut tm,
        matrices,
    )?;
    let now = Instant::now();
    let (packing, equations) =
        PackingCommitment::prove(&mut prover.bound(backend.as_ref()), state, claim)?;
    let (opening, t) = prover.finish((equations, ()))?;
    let proof = Parsed {
        root,
        fingerprints,
        front,
        packing,
        opening,
    };
    let body = wire::encode(role, &proof, &geom, f).map_err(|e| e.to_string())?;
    let bytes = t.append_final_seal(body).into_bytes();
    let bytes = wire::compress(bytes, &proof, &geom, f).map_err(|e| e.to_string())?;
    tm.backend_ms = ms(now);
    Ok((bytes, tm))
}

/// Replay the same transcript without the trace. Compact decoding alone
/// provides no authentication. finish_compact must validate rows and seal.
fn verify_core(
    public: &[u8],
    role: Role,
    bytes: &[u8],
    matrices: protocol::Matrices<'_>,
) -> Res<Timings> {
    role.validate(public)?;
    let mut tm = Timings::default();
    let now = Instant::now();
    let backend = packing::setup(role)?;
    let f = backend.parameters.field();
    let d = BinaryInterpolatorFactory::full_field(f);
    let param = prepare_parameter(backend.layout.witness_count, role.config(), &d)?;
    let geom = param.geometry();
    let proof = wire::parse(role, bytes, &geom, f).map_err(|e| e.to_string())?;
    let joint = JointParam::new((Field::new(param, &d)?, ()))?;
    let mut verifier = joint.receive(
        &proof.root,
        (proof.fingerprints.clone(), ()),
        session(public, role),
    );
    tm.commit_ms = ms(now);
    let (claim, _) = gkr::run(
        f,
        verifier.bound(&()).transcript(),
        public,
        role,
        None,
        &proof.front,
        &mut tm,
        matrices,
    )?;
    let now = Instant::now();
    let eq =
        PackingCommitment::reduce(&mut verifier.bound(backend.as_ref()), claim, &proof.packing)?;
    let _verified = verifier.finish_compact(
        (eq, ()),
        proof,
        |p| &mut p.opening,
        |p| wire::encode(role, p, &geom, f).map_err(|e| e.to_string()),
        bytes.last_chunk::<32>().ok_or("missing proof seal")?,
    )?;
    tm.backend_ms = ms(now);
    Ok(tm)
}
