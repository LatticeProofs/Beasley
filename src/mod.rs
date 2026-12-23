#![allow(unreachable_pub)]
//! Beasley proof frontend for one Longfellow v2 participant per party.
//!
//! Start in `voprf` for the two exchanges or `voprf::merged` for one.
//! Both paths assemble the same statements and enter `prove_core` or
//! `verify_core` here. Their transcript domains are intentionally distinct.
//! `layout` fixes the witness shape, `gkr` reduces the relation, `packing`
//! binds it to the binary commitment, and `wire` encodes the sealed proof.

#[cfg(all(feature = "hash-prg", feature = "mds"))]
compile_error!("choose only one of hash-prg and mds");

mod keccak;
mod lattice;
mod layout;
mod packing;
use lattice::server;
mod gkr;
mod tree;
pub mod voprf;
mod wire;

pub const PK: usize = server::PK_BYTES;
pub const SK: usize = server::SK_BYTES;
pub const RESPONSE: usize = server::RESPONSE_BYTES;
use lattice::SUFFIX as EXTRA;
use layout::{Role, ALL_STATE_BITS, CHI_ROUNDS, INPUT_BITS, STATE_BITS};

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
            polygero::{
                FieldProof, JointPolygeroProof, PolygeroCommitment, PolygeroConfig,
                PolygeroGeometry,
            },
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
/// Two commitment seeds followed by the reconstructed C_x, c_r and d_x.
pub const STATEMENT_BYTES: usize = lattice::STMT_LEN;

// Keep the slot namespace independent of proof optimizations. Switching a
// proof codec or PCS width must not give a second use of the same opening.
const LAYOUT_DOMAIN: &[u8] = if cfg!(feature = "joint-mask") {
    b"P21/"
} else if cfg!(feature = "packed") {
    b"P20/"
} else {
    b""
};

impl Role {
    // Fixed profiles, never read from an untrusted message. The size model
    // includes two masked fingerprints and the expected Merkle frontier.
    #[cfg(feature = "nizk-pcs")]
    fn config(self) -> PolygeroConfig {
        let (k, s, n) = match self {
            Self::Client => (154, 13, 38316),
            Self::Server if cfg!(feature = "binding-rows") => (120, 11, 29352),
            Self::Server => (131, 11, 31948),
            #[cfg(feature = "binding-rows")]
            Self::Key => (117, 10, 28172),
        };
        PolygeroConfig { k, s, n, t: 33 }
    }

    #[cfg(not(feature = "nizk-pcs"))]
    fn config(self) -> PolygeroConfig {
        if !cfg!(feature = "tuned") {
            return PolygeroConfig {
                k: 349,
                s: 12,
                n: 2443,
                t: 84,
            };
        }
        // Certificates have the same profile in both binding-row builds.
        #[cfg(feature = "binding-rows")]
        if self == Self::Key {
            return PolygeroConfig {
                k: 117,
                s: 10,
                n: 28172,
                t: 33,
            };
        }
        // See scripts/check_profiles.py. Each triple passes the upstream
        // rank, opening and second-moment inequalities for 50 queries.
        // Rows: original, packed, joint-mask. Columns: separate, joint, aligned.
        let (k, s, n) = if self == Self::Server {
            (169, 12, 6159)
        } else {
            let layout =
                usize::from(cfg!(feature = "packed")) + usize::from(cfg!(feature = "joint-mask"));
            let gkr =
                usize::from(cfg!(feature = "joint-gkr")) + usize::from(cfg!(feature = "aligned"));
            let profiles = if cfg!(feature = "hash-prg") {
                [
                    [(211, 12, 7708), (212, 12, 7744), (205, 12, 7486)],
                    [(205, 12, 7486), (206, 12, 7523), (200, 12, 7302)],
                    [(197, 12, 7192), (198, 12, 7228), (192, 12, 7007)],
                ]
            } else if cfg!(feature = "mds") {
                [
                    [(278, 16, 10469), (282, 16, 10617), (275, 16, 10359)],
                    [(269, 16, 10138), (272, 16, 10248), (280, 16, 10543)],
                    [(264, 15, 9880), (281, 16, 10580), (260, 15, 9733)],
                ]
            } else {
                [
                    [(306, 18, 11647), (296, 17, 11205), (303, 18, 11537)],
                    [(298, 17, 11279), (301, 18, 11463), (295, 17, 11169)],
                    [(293, 17, 11095), (296, 17, 11205), (290, 17, 10985)],
                ]
            };
            profiles[layout][gkr]
        };
        PolygeroConfig { k, s, n, t: 50 }
    }
}

// The "split" prefix is part of the existing mapping identifiers. The merged
// schedule adds a distinct outer prefix in session(). Keep these bytes stable.
#[cfg(feature = "mds")]
const DOMAIN: &[u8] =
    b"Beasley-QFRS/split/R1-R2A/v3-quadratic/Goldilocks512-u2=7/SHAKE256-64-151-CAUCHY2560x7/GF128-87/Polygero-v2";
#[cfg(all(feature = "hash-prg", not(feature = "mds")))]
const DOMAIN: &[u8] =
    b"Beasley-QFRS/split/R1-R2A/v3-quadratic/Goldilocks512-u2=7/SHAKE256-19-HashPRG-CBD2-v1/GF128-87/Polygero-v2";
#[cfg(not(any(feature = "mds", feature = "hash-prg")))]
const DOMAIN: &[u8] =
    b"Beasley-QFRS/split/R1-R2A/v3-quadratic/Goldilocks512-u2=7/SHAKE256-96-226/GF128-87/Polygero-v2";
impl Role {
    // Only a validated, reconstructed public statement reaches this routine.
    fn project(self, p: &[u8], alpha: [u64; 2], gamma: [u64; 2]) -> Res<(Vec<[u64; 2]>, [u64; 2])> {
        let request = || &p[PK..PK + STATEMENT_BYTES];
        match self {
            Role::Client => lattice::project(request(), alpha, gamma),
            #[cfg(feature = "binding-rows")]
            Role::Key => server::project_key(p, alpha, gamma),
            Role::Server => server::project2(
                &p[..PK],
                request(),
                &p[PK + STATEMENT_BYTES..],
                alpha,
                gamma,
            ),
        }
    }

    fn validate(self, p: &[u8]) -> Res<()> {
        #[cfg(feature = "binding-rows")]
        if self == Role::Key {
            return if p.len() == PK {
                Ok(())
            } else {
                Err("invalid key statement".into())
            };
        }
        if p.len() != PK + STATEMENT_BYTES + usize::from(self == Role::Server) * RESPONSE
            || p[..lattice::CK_BYTES] != p[PK..PK + lattice::CK_BYTES]
        {
            return Err("invalid public input or commitment keys".into());
        }
        Ok(())
    }
}

/// Called by each independent local worker before offline processing.
pub fn prewarm(setup: &[u8; 96]) -> Result<(), String> {
    lattice::prewarm(setup);
    prewarm_backend()?;
    Ok(())
}

/// Load only role-specific public matrices from a trusted local file.
/// A stale segment or a checksum failure forces local re-expansion.
pub fn load_public(path: &std::path::Path) -> Result<(), String> {
    lattice::local_params::open(path).map_err(|e| e.to_string())
}

pub fn save_public(path: &std::path::Path, setup: &[u8; 96], cr: &[u8]) -> Result<(), String> {
    lattice::local_params::save(path, setup, cr).map_err(|e| e.to_string())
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

#[derive(Copy, Clone)]
enum Flow {
    #[cfg(feature = "binding-rows")]
    KeyCertificate,
    Split,
    Merged,
}

fn session(statement: &[u8], role: Role, flow: Flow) -> Transcript {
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
    let mut ctx = match flow {
        #[cfg(feature = "binding-rows")]
        Flow::KeyCertificate => [b"BQFRS/key-certificate/v1\0".as_slice(), DOMAIN].concat(),
        Flow::Split => DOMAIN.to_vec(),
        Flow::Merged => [b"BQFRS/one-exchange/v1\0".as_slice(), DOMAIN].concat(),
    };
    ctx.extend_from_slice(LAYOUT_DOMAIN);
    if cfg!(feature = "binding-rows") {
        ctx.extend_from_slice(b"/binding-rows/3x5/noise63/v1\0");
    } else if cfg!(feature = "nizk-pcs") {
        ctx.extend_from_slice(b"/nizk-pcs/t33/v1\0");
    }
    // Bind the client proof schedule to both proofs, even though the
    // server's arithmetic relation is identical across the three schedules.
    if cfg!(feature = "aligned") {
        ctx.extend_from_slice(b"/joint-gkr/selector-last/aligned/v1\0");
    } else if cfg!(feature = "joint-gkr") {
        ctx.extend_from_slice(b"/joint-gkr/selector-last/cubic/v1\0");
    }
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
    // Logical projection input. The rate prefixes exclude sponge capacity.
    active: Vec<u8>,
    pads: Vec<u128>,
}

fn prepare(
    x: &[u8; 16],
    ck: &[u8; 64],
    cr: &[u8],
    rar: &[u8],
    prebits: &[u8],
    d0: &[u8],
) -> Res<(Vec<u8>, Secret)> {
    let (trace, last) = keccak::packed_trace(x);
    let shake = keccak::squeeze(&last);
    if shake != xof(x, keccak::OUT) {
        return Err("Keccak self-check failed".into());
    }
    let (public, suffix) = lattice::request_online(x, &shake, ck, cr, rar, prebits, d0);
    let mut data: Vec<u8> = bits(x).collect();
    for block in 0..keccak::BLOCKS {
        data.extend_from_slice(&last[keccak::STRIDE * block..keccak::STRIDE * block + STATE_BITS]);
    }
    data.extend_from_slice(&suffix);
    data.extend(bits(&random(5)).take(2 * tree::H));
    let active = bits(x)
        .chain(bits(&shake))
        .chain(suffix)
        .collect::<Vec<_>>();
    if data.len() != Role::Client.bits()
        || active.len() != tree::L
        || public.len() != STATEMENT_BYTES
    {
        return Err("R1 layout".into());
    }
    Ok((
        public,
        Secret {
            trace,
            data,
            active,
            pads: gkr::sample_pads(Role::Client),
        },
    ))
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
fn prove_core(public: &[u8], role: Role, secret: &Secret, flow: Flow) -> Res<(Vec<u8>, Timings)> {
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
        joint.commit((witness, ()), session(public, role, flow), &mut rng)?;
    tm.commit_ms = ms(now);
    let (claim, front) = gkr::run(
        f,
        prover.bound(&()).transcript(),
        public,
        role,
        Some(secret),
        &[],
        &mut tm,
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
fn verify_core(public: &[u8], role: Role, bytes: &[u8], flow: Flow) -> Res<Timings> {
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
        session(public, role, flow),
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
