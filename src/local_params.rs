//! Local public parameters for one slot. Only the ordinary offline commands
//! write this file. Never accept a cache supplied by another party.
#[cfg(not(feature = "joint-mask"))]
use super::CK1;
use super::{matrix, server::CK2, CK3, CK3_COLS, CK3_ROWS, CR_BYTES, N, VR};

use std::{
    cell::RefCell,
    fs::{File, OpenOptions},
    io::{self, Read, Seek, SeekFrom, Write},
    os::unix::fs::OpenOptionsExt,
    path::Path,
    time::Instant,
};
// Joint-mask never evaluates a separate commitment to x.
const SEGMENTS: usize = if cfg!(feature = "joint-mask") { 3 } else { 4 };
const LAYOUT: [(&[u8], usize, usize); SEGMENTS] = [
    #[cfg(not(feature = "joint-mask"))]
    (CK1, 6, 11),
    (CK3, CK3_ROWS, CK3_COLS),
    (CK2, 15, 20),
    (VR, 5, 10),
];
thread_local! {static INPUT:RefCell<Option<File>>=const {RefCell::new(None)};}
fn stamp(tag: &[u8], seed: &[u8], bytes: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(&[u8::from(cfg!(target_endian = "little"))]);
    for b in [b"QFRS/local-public/v2".as_slice(), tag, seed, bytes] {
        h.update(b);
    }
    *h.finalize().as_bytes()
}

pub(crate) fn save(path: &Path, setup: &[u8; 96], cr: &[u8]) -> io::Result<()> {
    if cr.len() != CR_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "invalid slot length",
        ));
    }
    let start = Instant::now();
    let mut io_time = std::time::Duration::ZERO;
    let mut f = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(path)?;
    io_time += start.elapsed();
    let seeds: [&[u8]; SEGMENTS] = [
        #[cfg(not(feature = "joint-mask"))]
        &setup[..32],
        &setup[32..64],
        &setup[64..],
        cr,
    ];
    for ((tag, rows, cols), seed) in LAYOUT.into_iter().zip(seeds) {
        let v = matrix(tag, seed, rows, cols);
        // SAFETY: u64 has no padding, all bytes are initialized, and the
        // borrow ends before v is dropped. Files are machine-local.
        let bytes = unsafe { std::slice::from_raw_parts(v.as_ptr().cast::<u8>(), v.len() * 8) };
        let checksum = stamp(tag, seed, bytes);
        let begin = Instant::now();
        f.write_all(&checksum)?;
        f.write_all(bytes)?;
        io_time += begin.elapsed();
    }
    let begin = Instant::now();
    f.sync_all()?;
    io_time += begin.elapsed();
    println!(
        "public_file write_ms={:.6} all_ms={:.6}",
        io_time.as_secs_f64() * 1e3,
        start.elapsed().as_secs_f64() * 1e3
    );
    Ok(())
}

pub(crate) fn open(path: &Path) -> io::Result<()> {
    let start = Instant::now();
    let f = File::open(path)?;
    let n: usize = LAYOUT.iter().map(|&(_, r, c)| 32 + 8 * N * r * c).sum();
    if f.metadata()?.len() != n as u64 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "public file length",
        ));
    }
    INPUT.set(Some(f));
    println!(
        "public_file open_ms={:.6}",
        start.elapsed().as_secs_f64() * 1e3
    );
    Ok(())
}

pub(super) fn fetch(tag: &[u8], seed: &[u8], rows: usize, cols: usize) -> Option<Vec<u64>> {
    INPUT.with_borrow_mut(|input| {
        let f = input.as_mut()?;
        let mut offset = 0;
        for (t, r, c) in LAYOUT {
            if (t, r, c) == (tag, rows, cols) {
                let start = Instant::now();
                let mut hash = [0; 32];
                f.seek(SeekFrom::Start(offset)).ok()?;
                f.read_exact(&mut hash).ok()?;
                let mut v = vec![0u64; r * c * N];
                // SAFETY: a mutable u64 buffer can hold any byte pattern.
                // Its byte view is used exclusively until the digest check.
                let bytes = unsafe {
                    std::slice::from_raw_parts_mut(v.as_mut_ptr().cast::<u8>(), v.len() * 8)
                };
                f.read_exact(bytes).ok()?;
                let read = start.elapsed();
                if hash != stamp(tag, seed, bytes) || v.iter().any(|&a| a >= super::Q) {
                    return None;
                }
                println!(
                    "segment read_ms={:.6} check_ms={:.6} segment_bytes={}",
                    read.as_secs_f64() * 1e3,
                    (start.elapsed() - read).as_secs_f64() * 1e3,
                    32 + 8 * r * c * N
                );
                return Some(v);
            }
            offset += (32 + 8 * N * r * c) as u64;
        }
        None
    })
}

#[test]
fn public_cache_data_binding() {
    let temp = std::env::temp_dir().join(format!(
        "qfrs-check-{:x}",
        u128::from_le_bytes(crate::random(16).try_into().unwrap())
    ));
    let setup: [u8; 96] = std::array::from_fn(|i| i as u8);
    let cr = vec![33; CR_BYTES];
    save(&temp, &setup, &cr).unwrap();
    assert!(save(&temp, &setup, &cr).is_err());
    open(&temp).unwrap();
    let (first, rows, cols) = LAYOUT[0];
    let seed = if cfg!(feature = "joint-mask") {
        &setup[32..64]
    } else {
        &setup[..32]
    };
    assert_eq!(
        fetch(first, seed, rows, cols).unwrap(),
        super::expand_matrix(first, seed, rows, cols)
    );
    assert!(fetch(first, &[9; 32], rows, cols).is_none());
    assert_eq!(
        fetch(CK3, &setup[32..64], CK3_ROWS, CK3_COLS).unwrap(),
        super::expand_matrix(CK3, &setup[32..64], CK3_ROWS, CK3_COLS)
    );
    assert!(fetch(CK2, &setup[64..], 15, 20).is_some());
    #[cfg(feature = "joint-mask")]
    assert!(fetch(super::CK1, &setup[..32], 6, 11).is_none());
    assert!(fetch(VR, &cr, 5, 10).is_some());
    assert!(fetch(VR, &vec![42; cr.len()], 5, 10).is_none());
    let mut f = OpenOptions::new().write(true).open(&temp).unwrap();
    f.seek(SeekFrom::Start(32)).unwrap();
    let x = matrix(first, seed, rows, cols)[0];
    f.write_all(&(x ^ 1).to_ne_bytes()).unwrap();
    assert!(fetch(first, seed, rows, cols).is_none());
    f.set_len(17).unwrap();
    assert!(open(&temp).is_err());
    INPUT.set(None);
    std::fs::remove_file(temp).unwrap();
}
