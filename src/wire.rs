//! Wire order: version, root, fingerprints, frontend, packing, H, Z,
//! opened rows, nonces, Merkle frontier and seal.
//!
//! Both ends hash the full canonical body. The compact representation drops
//! one row of Z evaluations and two recoverable rows of the opening. Parsing
//! restores Z before the queries are derived. The verifier reconstructs and
//! authenticates the omitted rows once the query positions are known.

use super::*;
use crate::runtime::algebra::range_interpolation::interpolate_range;
use crate::runtime::v2::proto::polygero::codec::checked_body;
use std::io::{Error, ErrorKind, Result};
const MAGIC: &[u8; 8] = b"BQFRS001";
const COMPACT: &[u8; 8] = b"BQFRS002";

const FIELD_BYTES: usize = size_of::<u128>();
const DIGEST_BYTES: usize = 32;
const PACKING_DEGREE: usize = 128;
const OMITTED_ROWS: usize = 3;

fn bad() -> Error {
    Error::new(ErrorKind::InvalidData, "invalid QFRS proof layout")
}

fn take<const N: usize>(s: &mut &[u8]) -> Result<[u8; N]> {
    let (v, r) = s.split_first_chunk::<N>().ok_or_else(bad)?;
    *s = r;
    Ok(*v)
}

fn elt(s: &mut &[u8]) -> Result<E> {
    Ok(E::from(u128::from_le_bytes(take(s)?)))
}

pub(super) fn parse(role: Role, bytes: &[u8], geom: &PolygeroGeometry, f: &F) -> Result<Parsed> {
    let [response, opening] = FieldProof::<E>::wire_lengths(geom, FIELD_BYTES).ok_or_else(bad)?;
    let (k, t) = (geom.k, geom.t);
    // checked_body accounts separately for the version, frontier and seal.
    let fingerprints = 2 * FIELD_BYTES;
    let frontend = role.messages() * FIELD_BYTES;
    let packing = (PACKING_DEGREE + 1) * FIELD_BYTES;
    let compact = response + opening - OMITTED_ROWS * FIELD_BYTES * t;
    let nonces = t * DIGEST_BYTES;
    let fixed = DIGEST_BYTES + fingerprints + frontend + packing + compact + nonces;
    if !bytes.starts_with(COMPACT) {
        return Err(bad());
    }
    let mut data = checked_body(bytes, COMPACT.len(), fixed, CONFIG.t, CONFIG.n)?;
    let root = PolygeroCommitment {
        root: Digest {
            data: take(&mut data)?,
        },
    };
    let fingerprints = FingerprintResponse {
        values: [elt(&mut data)?, elt(&mut data)?],
    };
    let front = (0..role.messages())
        .map(|_| take(&mut data).map(u128::from_le_bytes))
        .collect::<Result<Vec<_>>>()?;
    let u = (0..PACKING_DEGREE)
        .map(|_| elt(&mut data))
        .collect::<Result<Vec<_>>>()?;
    let packing = PackingProof::TraceZero {
        u,
        a: elt(&mut data)?,
    };
    let opening = JointPolygeroProof::<Body>::read::<Error>(
        &mut data,
        CONFIG.t,
        CONFIG.n,
        |s| {
            let h = (0..k + geom.s).map(|_| elt(s)).collect::<Result<_>>()?;
            // A degree < 2k polynomial is fixed by 2k distinct samples.
            // The logical prefix is zero. Restore the original oracle
            // responses *before* absorbing H and Z into the transcript.
            let mut logical = vec![E::from(0u128); 2 * k];
            for x in &mut logical[t..] {
                *x = elt(s)?;
            }
            let domain = BinaryInterpolatorFactory::full_field(f);
            let z = interpolate_range(0, &logical, k..3 * k, &domain);
            Ok((
                FieldProof {
                    h,
                    z,
                    rows: vec![E::from(0u128); t * geom.nrow()],
                },
                (),
            ))
        },
        |b, s| {
            // Leave u and f* for finish_compact after the query draw.
            for x in &mut b.0.rows[t..t * (geom.nrow() - 1)] {
                *x = elt(s)?;
            }
            Ok(())
        },
    )?;
    Ok(Parsed {
        root,
        fingerprints,
        front,
        packing,
        opening,
    })
}

/// Transport wrapper around the already sealed, canonical proof. From the
/// original Z at k..3k retain its evaluations at t..2k. Subsequent rows are
/// m then data, omitting u and f*. Nonces, frontier and seal are unchanged.
pub(super) fn compress(
    mut bytes: Vec<u8>,
    p: &Parsed,
    geom: &PolygeroGeometry,
    f: &F,
) -> Result<Vec<u8>> {
    let (k, t) = (geom.k, geom.t);
    let (nonce, path) = p.opening.authentication_bytes();
    let nrows = geom.nrow();
    let row_bytes = FIELD_BYTES * t;
    let auth = bytes
        .len()
        .checked_sub(nonce + path + DIGEST_BYTES)
        .ok_or_else(bad)?;
    let rows = auth.checked_sub(nrows * row_bytes).ok_or_else(bad)?;
    let z_start = rows.checked_sub(2 * FIELD_BYTES * k).ok_or_else(bad)?;
    let domain = BinaryInterpolatorFactory::full_field(f);
    let z = interpolate_range(k, &p.opening.bodies.0.z, t..2 * k, &domain);
    for (dst, x) in bytes[z_start..rows - row_bytes]
        .chunks_exact_mut(FIELD_BYTES)
        .zip(z)
    {
        dst.copy_from_slice(&x.to_u128().to_le_bytes());
    }
    // Drop the first and last opened row (u and f*). Move the remaining
    // rows after the shorter Z, then slide the authenticated suffix down.
    bytes.copy_within(rows + row_bytes..auth - row_bytes, rows - row_bytes);
    bytes.copy_within(auth.., auth - OMITTED_ROWS * row_bytes);
    bytes.truncate(bytes.len() - OMITTED_ROWS * row_bytes);
    bytes[..COMPACT.len()].copy_from_slice(COMPACT);
    Ok(bytes)
}

/// Canonical uncompressed body, including all terminal rows, used by the seal.
pub(super) fn encode(role: Role, p: &Parsed, geom: &PolygeroGeometry, f: &F) -> Result<Vec<u8>> {
    let mut buf = MAGIC.to_vec();
    buf.extend_from_slice(&p.root.root.data);
    p.fingerprints.write(&mut buf, f);
    if p.front.len() != role.messages() {
        return Err(bad());
    }
    for x in &p.front {
        buf.extend_from_slice(&x.to_le_bytes())
    }
    let PackingProof::TraceZero { u, a } = &p.packing else {
        return Err(bad());
    };
    if u.len() != PACKING_DEGREE {
        return Err(bad());
    }
    for x in u.iter().chain([a]) {
        buf.extend_from_slice(&x.to_u128().to_le_bytes())
    }
    p.opening.write_to_buf::<Error>(
        &mut buf,
        CONFIG.t,
        CONFIG.n,
        |b, s| b.0.write_response(s, geom, f),
        |b, s| b.0.write_rows(s, geom, f),
    )?;
    Ok(buf)
}
