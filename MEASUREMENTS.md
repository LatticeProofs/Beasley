# Measurement protocol

## Configurations

The runner builds all seven configurations before collecting data. It uses a locked dependency graph and Cargo's release profile with Rust 1.95.0 on both hosts. The same implementation runs each configuration sequentially on one thread.

- [Sphere](results/environment.json) uses logical CPU 40 on an AMD EPYC 9634 under Linux with `-C target-cpu=native`. The exact invocation is `bash reproduce.sh full --cpu 40 --out runs/paper` on that host.
- [Apple M4](results/macos/environment.json) uses the native arm64 toolchain on macOS with `-C target-cpu=native -C target-feature=+aes,+sha2,+neon`. macOS schedules the thread without a fixed CPU assignment. Run `bash reproduce.sh full --out runs/paper`.
- Both manifests record the measured Git revision, source digest, CPU features, compiler flags and executable checksums. The source digest covers the build and protocol inputs, so it can be checked from a ZIP without a Git checkout.

| Preset | Rank | SHAKE256 blocks | Client schedules | Active product trees |
|---|---:|---:|---|---:|
| B2-256 | 5 | 151 | JointAligned, Separate (control) | 2 |
| B2-256 | 6 | 182 | JointAligned | 2 |
| Q64-256 | 9 | 484 | JointAligned, Separate | 6 |
| Q64-256 | 11 | 591 | JointAligned, Separate | 6 |

Each configuration uses the matching Table 2 client and server Polygero profiles with 50 queries. The executable checks both word counts, including the two masked fingerprints. Rank 6 has only the JointAligned profile in the paper. The additional rank-5 Separate run is kept in its own CSV so that the six Table 5 rows can be regenerated directly.

## Implementation and timing boundaries

- The client and server use the same public setup. Setup expands the two 32-byte seeds into commitment keys and precomputes their NTTs. The program records this work and key generation separately in `setup_ns` and `keygen_ns`. Neither enters the online totals.
- Each party independently expands the request matrix from the transmitted commitment. Request keeps its public matrix in the client state until Finalize. The server expands its own copy inside the client verification timer and uses it for the ring product and the server proof. No party reuses a secret, challenge, mask or proof across trials.
- The x86-64 fast paths use AVX-512 for packed Keccak data and VPCLMULQDQ for binary field products. The arm64 paths use NEON for packing and Keccak, and PMULL for binary field products. The aligned tree folds contiguous halves in transcript order. Tests compare these kernels against scalar or dense calculations. NTT tests compare all three primes against direct negacyclic convolution.
- On glibc the launcher sets `MALLOC_MMAP_THRESHOLD_=33554432` and `MALLOC_TRIM_THRESHOLD_=268435456` in the protocol processes. This allows the allocator to reuse large temporary buffers. The settings are included in the run manifest. CPU affinity applies to the protocol after compilation. No exclusive reservation of the physical core is assumed.

## Verifier cross-check

The verifier evaluates the batching and constraint polynomials at the 50 queried positions. It reuses public interpolation denominators for identical source points. Queries, commitments, random masks, transcripts and all authentication checks are recomputed for each proof. For a differential check of every selected value against the full interpolation path, run the following after `bash reproduce.sh smoke`:

```bash
RUSTFLAGS="-C target-cpu=native" cargo run --release --locked --features m5,aligned,check-interpolation -- test
```

The check feature is excluded from timed builds.

## One trial

1. Generate new public parameters, a server key, an empty replay set and a uniform 128-bit input. Start a fresh transcript and draw fresh proof randomness for each proof.
2. Time Request, BlindEval and Finalize separately with a monotonic clock. Request includes blinding, packing and client proving. BlindEval includes client verification, the SHA-256 replay check, noise generation, ring operations and server proving. Finalize includes server verification, unblinding, rounding and hashing.
3. Time direct Eval on the same key and input. Generate an independent request for that input, time the semi-honest BlindEval with the second proof omitted and finalize it separately. Count the actual second request and response for this measurement.
4. Require both client outputs to equal direct Eval. Replay the first request and require rejection. This replay, key generation, setup, consistency checks and additional client work for the semi-honest exchange are outside the three main phase timings. The program aborts on a failed check.

Each process performs three warm-ups followed by ten recorded trials. The trial loop excludes network latency, TLS and persistent storage. Component timers are nested in their phase timers. The server lattice timer includes sampling, ring products and response encoding. The prototype serializes messages in memory. Each phase measures elapsed time from invocation to return.

## From CSV to tables

The raw files record nanoseconds and bytes. The parser validates every run number, profile, verification flag, fixed payload length and proof length identity. The report script uses decimal arithmetic and rounds only for display.

- Table 1 adds the unrounded Request and Finalize medians for client time. The server column uses the BlindEval median.
- Table 3 excludes proofs and the 64 public setup bytes. A polynomial contains 512 coefficients. Each coefficient occupies 64 bits in B2-256 and 57 bits per limb in Q64-256. Commitments use one limb.
- Table 5 takes the median of the per-trial request plus response byte counts, including both proofs and excluding framing. It uses 1,024 bytes per KiB. Independently computed medians need not add up.
- Section 5 compares rank-9 JointAligned with Separate using Separate as the denominator. The million-query estimate multiplies rank-5 client time and traffic by one million.
- Appendix D estimates online bytes by subtracting the offline commitment and server vector from the measured total and adding the 16-byte mask. The slot identifier is extra. The paper benchmarks the one-round protocol only.
- The protocol run does not generate Table 4 or the paper's analytical bounds. Comparisons with other systems retain the cited measurements.

To regenerate just the tables from the 60 paper rows, with Python alone, run

```bash
python3 scripts/paper_results.py results/samples.csv --out runs/recomputed
python3 scripts/paper_results.py results/samples.csv --check results/report
```

Use `results/macos/samples.csv` and `results/macos/report` for the corresponding Apple M4 reports. Each platform uses its own fresh random trials, including for communication sizes.

## Implementation sources

The implementation adapts the Longfellow patch, proof codec, packing, Keccak and sumcheck kernels from the authors' earlier Beasley code at revision `98d3d043f31ddb343ece63d235f6280b3137c7e9`. The one-round API, encoding, prime and RNS arithmetic, error sampling, projections, multi-tree reduction and benchmark driver follow the paper profiles in this repository. All build inputs are in this repository or fetched by the public, pinned build. The earlier repository is not a dependency.

Longfellow is maintained by the Longfellow authors and distributed under its [upstream license](https://github.com/longfellow-zk/longfellow-zk/blob/fde2947ad7d3b9a7ea603711da63739faf26ae21/LICENSE). The adapter modifies the upstream checkout in the ignored `upstream/` directory. The preparation script checks the exact revision and patch on each run.
