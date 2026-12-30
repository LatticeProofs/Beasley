//! Fixed public packing parameters. Each proof still creates a fresh
//! transcript, RNG, commitment, masks and opening.
use super::*;
use crate::runtime::algebra::packing::{binary::Gf2, PackingExtension};
use std::{
    collections::HashMap,
    sync::{Arc, Mutex, OnceLock},
};

#[path = "packkern.rs"]
mod kernel;
pub(super) struct Binary;
impl PackingExtension for Binary {
    type Base = Gf2;
    type Ambient = F;
    fn native_pack(&self, f: &F, bits: &[bool]) -> Option<Res<Vec<E>>> {
        #[cfg(any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        ))]
        if kernel::available() {
            // SAFETY: all required features were checked.
            return Some(Ok(unsafe { kernel::pack(bits) }
                .into_iter()
                .map(E::from)
                .collect()));
        }
        Binary128Extension.native_pack(f, bits)
    }

    fn native_projection(
        &self,
        _rows: &[E],
        _v: &[E],
        _dual: &[E],
        _transpose: bool,
    ) -> Option<Vec<E>> {
        #[cfg(any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        ))]
        if kernel::available() {
            let scale = _dual[127].to_u128();
            let tile = |row: &[E]| {
                let mut u = [0u128; 128];
                for (i, w) in row.iter().enumerate() {
                    u[127 - i] = w.to_u128();
                }
                u
            };
            if _transpose {
                let mut out = [0u128; 128];
                for (row, word) in _rows.chunks(128).zip(_v) {
                    let mut u = tile(row);
                    // The common dual denominator can multiply the word once.
                    // SAFETY: feature checks above, full tile.
                    unsafe { kernel::transform(&mut u, mul(scale, word.to_u128())) };
                    for (a, b) in out.iter_mut().zip(u) {
                        *a ^= b;
                    }
                }
                return Some(out.into_iter().map(E::from).collect());
            }
            let v = std::array::from_fn(|i| mul(scale, _v[i].to_u128()));
            let out = _rows
                .chunks(128)
                .map(|row| {
                    let mut u = tile(row);
                    // SAFETY: same features and full tile.
                    E::from(unsafe { kernel::dot_numerators(&mut u, &v) })
                })
                .collect();
            return Some(out);
        }
        None
    }

    fn native_coefficients(&self, f: &F, row: &[E], dual: &[E]) -> Option<Vec<E>> {
        #[cfg(any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        ))]
        if kernel::available() {
            assert!(row.len() <= 128);
            let mut cols = [0u128; 128];
            for (i, w) in row.iter().enumerate() {
                cols[127 - i] = w.to_u128();
            }
            // SAFETY: all required features were checked, in a complete tile.
            unsafe { kernel::transform(&mut cols, dual[127].to_u128()) };
            return Some(cols.into_iter().map(E::from).collect());
        }
        Binary128Extension.native_coefficients(f, row, dual)
    }

    fn native_dual_basis(&self, f: &F) -> Option<Vec<E>> {
        Binary128Extension.native_dual_basis(f)
    }

    fn binary128_profile(&self) -> bool {
        true
    }

    fn base(&self) -> &Gf2 {
        Binary128Extension.base()
    }

    fn degree(&self) -> usize {
        128
    }

    fn embedding_id(&self) -> Vec<u8> {
        Binary128Extension.embedding_id()
    }

    fn embed(&self, f: &F, x: &bool) -> E {
        Binary128Extension.embed(f, x)
    }

    fn native_basis(&self, f: &F) -> Vec<E> {
        Binary128Extension.native_basis(f)
    }

    fn coordinates_into(&self, f: &F, x: &E, out: &mut [bool]) {
        Binary128Extension.coordinates_into(f, x, out)
    }

    fn relative_frobenius(&self, f: &F, x: &E) -> E {
        Binary128Extension.relative_frobenius(f, x)
    }

    fn relative_trace(&self, f: &F, x: &E) -> E {
        Binary128Extension.relative_trace(f, x)
    }
}

type Backend = Arc<PackingCommitment<Binary>>;
type Layouts = HashMap<(usize, usize), Backend>;
pub(super) fn setup(role: Role) -> Res<Backend> {
    // Count and pad length are internal role constants, never taken from a packet.
    // All roles here have a single, fixed polynomial basis and field.
    static LAYOUTS: OnceLock<Mutex<Layouts>> = OnceLock::new();
    let mut map = LAYOUTS
        .get_or_init(Default::default)
        .lock()
        .map_err(|_| "packing parameter lock")?;
    let key = (role.bits(), role.pads());
    if let Some(p) = map.get(&key) {
        return Ok(Arc::clone(p));
    }
    let p = Arc::new(PackingCommitment::new(
        F::new(),
        PackingLayout::new(key.0, key.1, 128)?,
        Binary,
    )?);
    map.insert(key, Arc::clone(&p));
    Ok(p)
}
