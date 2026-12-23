# HashPRG single-input proof experiments

This branch starts at [HashPRG 5caeef5](https://github.com/LatticeProofs/Beasley/commit/5caeef5e2a1323d3e5ba726f1ebcdbc9dcd123fe). The original build remains the default. The two new switches are independent. All experiments use the joint mask, tuned parameters and aligned GKR. Each row corresponds to **one input and two proofs**. No requests share a proof.

* For the smallest measured proof pair use both switches. This saves 9,536 B per merged exchange at the median, at a considerable time cost.
* For the fastest measured repeated evaluation use binding rows alone. In the fixed-key library benchmark the median was 73.11 ms, compared with 74.60 ms for the baseline. The small timing difference is specific to this host and workload.
* For one use including key transfer the smallest option here was PCS tuning alone at 225,888 B. Key distribution and certificate verification change the tradeoff.

These are research profiles. No end-to-end 128-bit soundness or quantum-security claim is made. Use synthetic data and disposable keys.

## Merged exchange

[Per-trial CSV, geometry, environment and summaries](benchmark/nizk-optimize/merged). The numbers are medians from 30 trials per configuration. P1/V1 measure the client proof and its verification. P2/V2 measure the server proof and its verification. Proof timers sum commitment or parsing, projection, Keccak, tree and backend work. Preparation, certificate verification and file operations are separate.

| Profile | π₁ B | P1 ms | V1 ms | π₂ B | P2 ms | V2 ms | Both proofs B |
|---|---:|---:|---:|---:|---:|---:|---:|
| baseline | 47,776 | 21.01 | 14.09 | 34,784 | 15.65 | 12.53 | 82,496 |
| pcs | 43,408 | 61.73 | 38.78 | 30,768 | 47.92 | 33.51 | 74,192 |
| binding-only | 47,824 | 20.74 | 12.16 | 34,256 | 14.08 | 7.34 | 82,016 |
| binding | 43,376 | 61.58 | 37.65 | 29,568 | 42.52 | 23.59 | 72,960 |

Each request carries 45,072 B before π₁. A reply carries 45,056 B before π₂. The merged exchange has no per-input offline phase. First use includes the complete public key and certificate, when applicable. Setup distribution and network latency are excluded. Merkle frontier lengths vary. Every total is calculated per trial before taking the median, so column medians need not add up.

| Profile | Public key B | Request B | Reply B | Exchange B | First use B | Exchange ms, median / p95 |
|---|---:|---:|---:|---:|---:|---:|
| baseline | 61,568 | 92,848 | 79,840 | 172,624 | 234,192 | 97.49 / 98.64 |
| pcs | 61,568 | 88,480 | 75,824 | 164,320 | 225,888 | 217.02 / 219.58 |
| binding-only | 102,096 | 92,896 | 79,312 | 172,144 | 274,320 | 140.31 / 141.86 |
| binding | 102,160 | 88,448 | 74,624 | 163,088 | 265,136 | 253.19 / 254.71 |

The fresh-key CLI starts a worker per party per trial. Each worker checks its certificate once on first use. The client reuses that validation for finalization. The combined profile took 40.67 ms to create the certificate during key generation and 28.71 / 28.74 ms for the client / server to validate it. Key generation is outside the exchange timer. Both validations are inside it.

The size tradeoff is visible in the stage timings. Moving from baseline to PCS alone increased the client codeword from 7,007 to 38,316 positions. The client commitment stage rose from 9.08 to 48.20 ms. The server commitment stage rose from 7.19 to 38.16 ms. Verification of π₂ spent 25.18 ms in the backend versus 4.23 ms in the baseline. With both switches, the smaller server witness saves a further 1,232 B on the median proof pair relative to PCS alone.

## Repeated use of a validated key

[Raw fixed-key trials](benchmark/nizk-optimize/resident). [The library example](examples/resident.rs) runs one client and one issuer thread on the same logical CPU. Each profile uses one fresh key, three warmups and 30 separate merged requests with new inputs, blindings, masks and slot reservations. Each thread checks the certificate before measurements. All trials include request preparation, a channel handoff, the issuer's durable slot ledger, response generation, proof checks and finalization. Key setup, public verification of the full transcript and the independent Eval check are outside the timer. No network or CLI startup is involved. Use this table for steady-state comparisons within the same harness.

| Profile | P1 / V1 ms | P2 / V2 ms | Request ms | Issuer and handoff ms | Finalize ms | Total ms, median / p95 |
|---|---:|---:|---:|---:|---:|---:|
| baseline | 20.40 / 10.66 | 15.41 / 7.97 | 23.28 | 41.92 | 9.38 | 74.60 / 74.99 |
| pcs | 60.81 / 36.18 | 48.84 / 30.03 | 63.69 | 100.94 | 31.45 | 196.10 / 196.28 |
| binding-only | 20.38 / 10.67 | 13.77 / 7.14 | 23.28 | 41.04 | 8.77 | 73.11 / 73.14 |
| binding | 60.74 / 36.22 | 41.83 / 23.29 | 63.65 | 94.68 | 24.99 | 183.23 / 183.49 |

## Split exchange

[Per-trial CSV, geometry, environment and summaries](benchmark/nizk-optimize/split). One independent slot per input, 65,536 B offline in every profile. Fresh-key workers do certificate verification during that phase. The online message includes a 32 B slot identifier. Each proof timing excludes preparation.

| Profile | π₁ B | P1 / V1 ms | π₂ B | P2 / V2 ms | Online B | Total B | Online / total ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| baseline | 47,792 | 20.88 / 10.17 | 34,736 | 15.53 / 8.11 | 107,136 | 172,672 | 60.98 / 100.80 |
| pcs | 43,232 | 61.49 / 34.97 | 30,768 | 47.73 / 29.17 | 98,640 | 164,176 | 179.98 / 220.05 |
| binding-only | 47,792 | 20.77 / 10.10 | 34,240 | 14.01 / 7.22 | 106,624 | 172,160 | 58.87 / 143.80 |
| binding | 43,344 | 61.61 / 35.58 | 29,472 | 42.39 / 23.53 | 97,456 | 162,992 | 170.25 / 257.04 |

## What the switches do

`--nizk-pcs` reduces the number of opened positions from 50 to 33. `--binding-rows` adds a separately validated public key proof and changes the online server relation. The [parameter checker](scripts/check_profiles.py) evaluates rank, opening and overlap with exact integer arithmetic. The verifier fixes each profile at build time. Transcript domains distinguish the certificate and both exchange schedules and bind the PCS geometry.

| Profile | Client (k,s,n,t) | Server (k,s,n,t) |
|---|---|---|
| baseline | 192,12,7007,50 | 169,12,6159,50 |
| pcs | 154,13,38316,33 | 131,11,31948,33 |
| binding-only | 192,12,7007,50 | 169,12,6159,50 |
| binding | 154,13,38316,33 | 120,11,29352,33 |

Both binding variants use (117,10,28172,33) for the key proof. The design borrows the public binding rows from [the lattice VRF](https://github.com/anthropics/crypto-notes/blob/main/notes/000013-pq-vrf/designs/d-lattice/README.md#3-the-design) and the separate key-validation stage from [Sylvanite](https://github.com/anthropics/crypto-notes/blob/main/notes/000005-pq-voprf/writeup/SPEC.md#8-key-proof). The proof engine remains Beasley's QFRS and Longfellow. There is no VRF response expansion here.

The setup supplies a domain-separated SHAKE expansion of the authenticated CK2 seed for a 3 × 5 matrix A★. No additional seed crosses the wire. The original public data is followed by three ring elements b★ = A★k + e★. This adds 12,288 B for a 73,856 B public body. The secret key stores the packed errors as well and is 4,560 B. The certificate is the compact proof in `public.bin.cert` beside `public.bin`. Distribute both files and authenticate the setup. Never distribute `secret.bin` or the slot ledger.

* At key generation the proof checks the original cₖ commitment and b★ against the same signed secret. Its 36,352 active bits include the original opening and three narrow error polynomials.
* During evaluation the server proves the b★, v and u equations with one k. The witness has 62,464 active bits instead of 72,192. The product tree goes from depth 17 to 16. The error bounds stay at 63 for b★ and v and 1,048,575 for u. Every slot still derives its own matrix from the client's commitment.
* The CLI reads and validates the sidecar on key use. The library requires `voprf::validate_key` on each thread before using a certified key. Its single-entry cache compares the full public body and certificate. A missing or mismatched proof fails verification. A standalone `verify-key SETUP PK` command persists no trust across processes.
* Rotating to a binding-row key changes the bytes hashed by Eval and Finalize. Treat it as a new key and token namespace. Use separate keys for experimental profiles. The two schedules for one key share a replay ledger.

The binding construction needs a joint security proof for the extra MLWE samples, commitment, certificate, online equations and HashPRG map. The original extraction, zero knowledge, challenge composition and Fiat–Shamir questions remain open. Functional tests and the three PCS inequalities do not establish those properties.

## Reproduction

Sphere w0, AMD EPYC 9634, Linux logical CPU 20, Rust 1.95.0 release with native CPU features. The fresh-key driver rotates the four profiles on each trial, runs three warmups and records 30 independent requests per profile per schedule. Each trial must pass public verification and agree with direct Eval. The separate resident driver times the four builds in sequence. Use an allowed CPU on the target machine and fresh output directories.

```bash
python3 -I -B scripts/check_profiles.py
common=(--hash-prg --joint-mask --tuned --aligned)
bash run.sh "${common[@]}" test
bash run.sh "${common[@]}" --nizk-pcs test
bash run.sh "${common[@]}" --binding-rows test
bash run.sh "${common[@]}" --nizk-pcs --binding-rows test
python3 -I -B scripts/nizk_bench.py --cpu 20 --samples 30 --warmup 3 --out build/fresh-results
bash scripts/resident.sh 20 build/resident-results
```

The fresh-key driver writes `samples.csv`, `summary.csv` and a build record in each mode and profile directory. The resident driver writes one CSV per profile. The reports contain metadata, lengths and timings only.
