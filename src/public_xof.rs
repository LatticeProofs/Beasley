//! Public matrix expansion via OpenSSL libcrypto. Message mapping
//! and the prover's independent SHAKE self-check stay in Rust.
use std::ffi::{c_int, c_void};

#[link(name = "crypto")]
unsafe extern "C" {
    fn EVP_MD_CTX_new() -> *mut c_void;
    fn EVP_MD_CTX_free(ctx: *mut c_void);
    fn EVP_shake256() -> *const c_void;
    fn EVP_DigestInit_ex(ctx: *mut c_void, md: *const c_void, engine: *mut c_void) -> c_int;
    fn EVP_DigestUpdate(ctx: *mut c_void, data: *const c_void, len: usize) -> c_int;
    fn EVP_DigestFinalXOF(ctx: *mut c_void, out: *mut u8, len: usize) -> c_int;
}

pub fn shake256(input: &[u8], len: usize) -> Option<Vec<u8>> {
    let mut out = vec![0u8; len];
    // SAFETY: an owned context lives for this call only. All buffers stay
    // valid for the full supplied lengths and no Rust references escape.
    unsafe {
        let ctx = EVP_MD_CTX_new();
        if ctx.is_null() {
            return None;
        }
        let md = EVP_shake256();
        let ok = !md.is_null()
            && EVP_DigestInit_ex(ctx, md, std::ptr::null_mut()) == 1
            && EVP_DigestUpdate(ctx, input.as_ptr().cast(), input.len()) == 1
            && EVP_DigestFinalXOF(ctx, out.as_mut_ptr(), out.len()) == 1;
        EVP_MD_CTX_free(ctx);
        ok.then_some(out)
    }
}

#[test]
fn public_xof_matches_rustcrypto() {
    for n in [0, 16, 32, 135, 136, 137, 102420] {
        let message: Vec<_> = (0..n).map(|i| i as u8).collect();
        for len in [32, 136, 137, 204928, 3072128] {
            let fast = shake256(&message, len).unwrap();
            assert!(fast == crate::xof(&message, len));
        }
    }
}
