# Beasley

Rust implementation and measurements for *Beasley: Efficient Zero-Knowledge Proofs for Lattice-based Round-Optimal Oblivious Pseudorandom Functions*. One client request and one server reply produce a 32-byte output from a 16-byte input. The two roles exchange serialized messages in memory.

## Reproduce the paper

```bash
git clone https://github.com/LatticeProofs/Beasley.git
cd Beasley
bash reproduce.sh check                     # offline, recompute the reported numbers
bash reproduce.sh smoke                     # build and verify one complete exchange
bash reproduce.sh full --out runs/paper     # collect fresh measurements
cat runs/paper/report/summary.md            # compare with results/report/summary.md
```

**Start with [the measured tables](results/report/summary.md).** The offline check needs only Bash and Python 3.10+ with its standard library. It verifies the measured source digest, 70 sample records and five generated reports. It should print `Verified 60 paper trials, 10 control trials and 5 reports.`

**To run the protocol**, use Linux x86-64 with Git, Bash, Python 3.10+, a C toolchain and Rust with Cargo (tested with 1.95.0). The first build fetches [Longfellow v2 at fde2947](https://github.com/longfellow-zk/longfellow-zk/tree/fde2947ad7d3b9a7ea603711da63739faf26ae21) and locked crates. The launcher applies and verifies [the adapter](longfellow.patch) automatically. No administrator privileges, external datasets, private dependencies or server accounts are required.

| Goal | Command | Expected result |
|---|---|---|
| Verify archived data | `bash reproduce.sh check` | CSV, tables and checksums agree |
| Try rank 5 | `bash reproduce.sh smoke` | One verified B2-256 JointAligned trial |
| Run component and protocol tests | `bash reproduce.sh test` | All seven configurations pass |
| Pin a specific logical CPU | `bash reproduce.sh full --cpu 40 --out runs/cpu40` | New raw data and reports |
| Check a previous run | `bash reproduce.sh check --out runs/paper` | Reports match the saved samples |

All online timings use one thread on one logical CPU. SIMD stays on that CPU. The default is the first CPU allowed by the OS. Choose an idle CPU, leave its sibling idle if possible, and use a fresh output directory for each run. The commands print their output paths. Fresh keys and random proof openings make exact proof sizes vary. Compare medians on comparable hardware. The offline check is the way to reproduce the published tables exactly.

## Implementation

The fast path uses packed Keccak rounds, AVX-512 and vector carry-less multiplication. Public commitment matrices are prepared in Setup. Each party expands the request matrix once per exchange. The archived CSV also reports Setup and KeyGen separately. See [timing boundaries](MEASUREMENTS.md#implementation-and-timing-boundaries) for what each phase includes.

## Where to look

| Paper | Evidence |
|---|---|
| Figure 2, one-round protocol | [Request, BlindEval, Finalize, Eval and replay state](src/protocol.rs) |
| Table 1, measured Beasley rows | [Client and server medians](results/report/table1.csv) |
| Table 2, proof dimensions | [Profile constants](src/params.rs), [layout tests](src/layout.rs) and the runtime witness count check in [benchmark.rs](src/benchmark.rs) |
| Table 3, parameters and payloads | [Encoding](src/encoding.rs), [samplers](src/sampler.rs), [payload sizes](results/report/table3_payloads.csv) |
| Section 4, proof construction | [Keccak](src/keccak.rs), [QFRS](src/projection.rs), [product trees](src/tree.rs), [sumchecks](src/gkr.rs), [opening](src/mod.rs) |
| Table 5, all six rows | [Measurements](results/samples.csv), [computed medians](results/report/table5.csv) |
| Section 5 and Appendix D | [Stage times, percentage changes and communication estimates](results/report/derived.csv) |

[Measurement protocol](MEASUREMENTS.md) · [Machine and build metadata](results/environment.json) · [Additional rank-5 Separate run](results/extra.csv)

This research prototype uses variable-time sampling and secret-dependent operations. It keeps replay state in memory, with one server instance per key. It is intended for experiments with disposable keys. It has not undergone an independent security review.
