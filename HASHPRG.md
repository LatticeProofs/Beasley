# HashPRG on one CPU core

HashPRG reduced the optimized split client proof from **76.364 to 20.865 ms** to prove, **23.842 to 10.170 ms** to verify, and **61,616 to 47,952 bytes** against the original SHAKE96 build. The server proof uses the same relation and parameters across mappings within a profile.

[All 360 measured trials](benchmark/hash-prg-samples.csv) · [Median, mean and p95](benchmark/hash-prg-summary.csv) · [Benchmark driver](scripts/hash_prg_bench.py) · [Mapping implementation](src/hash_prg.rs)

**Research status.** We retained the experimental parameters below. The 128-bit quantum security target for this MLWE construction remains unverified. The tests check correctness, interoperability and packet accounting. The PCS checks cover only their three integer inequalities. Neither establishes the security of the map or the composed VOPRF. Use disposable keys and synthetic inputs.

## What changed

- The client proves 19 SHAKE256 permutations, down from 226 for SHAKE96 and 151 for MDS. The optimized client has 42,112 active bits and 1,562 PCS witness cells. SHAKE96 has 267,392 and 4,309 respectively. MDS has 185,920 and 3,356.
- The largest prover saving against SHAKE96 comes from the joint Keccak and tree rounds, down from 39.056 to 6.658 ms. The largest verifier saving comes from the packing and PCS backend, down from 13.594 to 5.335 ms. The verifier still replays all 24 Keccak layers.
- The client proof saves 13,664 bytes against SHAKE96. The PCS accounts for 11,168 of them, including 5,600 fewer opened-row bytes and 4,784 fewer response bytes. The remaining 2,496 bytes come from the GKR and carry transcript.
- Against MDS, the optimized split client proof uses 60.5% less proving time, 46.1% less verification time and 17.5% fewer bytes. In split mode, HashPRG with the default profile takes 19.002 ms to prove π₁ and sends 63,936 proof bytes. The communication optimizations trade 1.863 ms more proving time for 15,984 fewer proof bytes.

## How to read the tables

P1 is client proving and V1 is server verification of the request. P2 is server proving and V2 is client verification of the reply. All tables report medians in milliseconds or bytes. Totals are computed within each trial before aggregation. The median of a sum may differ from the sum of the component medians. The number of Merkle digests varies between trials.

Proof time sums five internal timers. The first covers setup and commitment or parsing and verifier initialization. QFRS includes the challenge draws and public projection. Joint rounds count under Keccak. Tree covers the remaining tree work and boundary equations. Backend includes packing, PCS opening or verification, and proof encoding or seal checks. Preparation is shown separately and excluded from proof time. In merged mode it includes input-dependent and input-independent witness work. In split mode the workers prewarm public matrices during preprocessing.

Each proof has one shared opening. The size tables group bytes by their actual wire fields. QFRS affects the projected weights without sending a separate response. The PCS subset includes the root, polynomial response, rows, nonces, frontier count and digests. Other includes the header, root, fingerprints, nonces, count and seal. The PCS subset overlaps these columns and is already in the total.

Command wall times include worker dispatch, local file I/O, replay checks and finalization. The full slot includes preprocessing and the online exchange. Key setup, independent public verification, direct Eval and network latency are outside the slot totals. See the CSVs for the control timings.

## Communication-optimized profile

All three maps use `--joint-mask --tuned --aligned`. Each uses its own 50-query client PCS profile. The server uses the same 50-query profile throughout.

### Communication-optimized split

| Map | P1 ms | V1 ms | π₁ B | P2 ms | V2 ms | π₂ B | Both proofs B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 76.364 | 23.842 | 61,616 | 15.240 | 8.098 | 34,848 | 96,464 |
| MDS | 52.830 | 18.877 | 58,112 | 15.243 | 8.100 | 34,800 | 92,912 |
| HashPRG | 20.865 | 10.170 | 47,952 | 15.470 | 8.093 | 34,800 | 82,752 |

| Map | Request ms | BlindEval ms | Finalize ms | Online ms | Request B | Reply B | Online B | Full slot ms | Full slot B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 79.698 | 40.977 | 10.250 | 131.004 | 82,144 | 38,944 | 121,088 | 170.061 | 186,624 |
| MDS | 56.125 | 35.961 | 10.264 | 102.303 | 78,640 | 38,896 | 117,536 | 141.315 | 183,072 |
| HashPRG | 23.145 | 27.373 | 10.236 | 60.816 | 68,480 | 38,896 | 107,376 | 100.564 | 172,912 |

Preprocessing uses one fresh slot per trial.

| Map | Client ms | Server ms | Combined ms | Client → server B | Server → client B |
| --- | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 12.552 | 26.509 | 39.092 | 24,576 | 40,960 |
| MDS | 12.585 | 26.568 | 38.990 | 24,576 | 40,960 |
| HashPRG | 12.879 | 26.825 | 39.741 | 24,576 | 40,960 |

#### Communication-optimized split stage times in ms

| Map and role | Prepare | Commit / parse | QFRS | Keccak / joint | Tree | Backend | Proof total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 prove1 | 2.041 | 17.767 | 1.014 | 39.056 | 12.281 | 6.141 | 76.364 |
| MDS prove1 | 2.001 | 15.078 | 0.998 | 24.731 | 7.378 | 4.597 | 52.830 |
| HashPRG prove1 | 1.115 | 8.958 | 0.831 | 6.658 | 2.777 | 1.623 | 20.865 |
| SHAKE96 verify1 | — | 0.610 | 1.066 | 1.476 | 7.074 | 13.594 | 23.842 |
| MDS verify1 | — | 0.515 | 1.066 | 1.476 | 5.063 | 10.723 | 18.877 |
| HashPRG verify1 | — | 0.332 | 0.837 | 1.395 | 2.227 | 5.335 | 10.170 |
| SHAKE96 prove2 | 0.349 | 7.104 | 0.978 | 0.000 | 5.535 | 1.619 | 15.240 |
| MDS prove2 | 0.331 | 7.093 | 0.979 | 0.000 | 5.545 | 1.621 | 15.243 |
| HashPRG prove2 | 0.334 | 7.086 | 0.971 | 0.000 | 5.784 | 1.621 | 15.470 |
| SHAKE96 verify2 | — | 0.307 | 0.993 | 0.000 | 2.588 | 4.200 | 8.098 |
| MDS verify2 | — | 0.305 | 0.991 | 0.000 | 2.608 | 4.188 | 8.100 |
| HashPRG verify2 | — | 0.304 | 0.982 | 0.000 | 2.585 | 4.212 | 8.093 |

#### Communication-optimized split wire fields in bytes

| Map and proof | GKR + carry | Packing | Response | Rows | Merkle | Other | Total | PCS subset |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 π1 | 18,256 | 2,064 | 13,392 | 15,200 | 10,992 | 1,712 | 61,616 | 41,224 |
| MDS π1 | 18,032 | 2,064 | 11,920 | 13,600 | 10,784 | 1,712 | 58,112 | 37,944 |
| HashPRG π1 | 15,760 | 2,064 | 8,608 | 9,600 | 10,208 | 1,712 | 47,952 | 30,056 |
| SHAKE96 π2 | 5,728 | 2,064 | 7,504 | 8,000 | 9,840 | 1,712 | 34,848 | 26,984 |
| MDS π2 | 5,728 | 2,064 | 7,504 | 8,000 | 9,792 | 1,712 | 34,800 | 26,936 |
| HashPRG π2 | 5,728 | 2,064 | 7,504 | 8,000 | 9,792 | 1,712 | 34,800 | 26,936 |

### Communication-optimized merged

| Map | P1 ms | V1 ms | π₁ B | P2 ms | V2 ms | π₂ B | Both proofs B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 75.667 | 27.350 | 61,680 | 15.304 | 12.647 | 34,752 | 96,384 |
| MDS | 52.736 | 22.681 | 58,032 | 15.319 | 12.517 | 34,848 | 92,880 |
| HashPRG | 20.950 | 13.905 | 47,760 | 15.617 | 12.506 | 34,720 | 82,528 |

| Map | Request ms | BlindEval ms | Finalize ms | Online ms | Request B | Reply B | Online B | Full slot ms | Full slot B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 85.513 | 66.143 | 14.718 | 166.445 | 106,752 | 79,808 | 186,512 | 166.445 | 186,512 |
| MDS | 62.388 | 61.422 | 14.553 | 138.366 | 103,104 | 79,904 | 183,008 | 138.366 | 183,008 |
| HashPRG | 29.860 | 52.583 | 14.524 | 97.043 | 92,832 | 79,776 | 172,656 | 97.043 | 172,656 |

The merged protocol uses one request and one response. All slot work is online.

#### Communication-optimized merged stage times in ms

| Map and role | Prepare | Commit / parse | QFRS | Keccak / joint | Tree | Backend | Proof total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 prove1 | 6.626 | 17.834 | 1.013 | 38.464 | 11.966 | 6.153 | 75.667 |
| MDS prove1 | 6.351 | 15.180 | 0.989 | 24.539 | 7.357 | 4.600 | 52.736 |
| HashPRG prove1 | 5.705 | 9.057 | 0.828 | 6.625 | 2.787 | 1.623 | 20.950 |
| SHAKE96 verify1 | — | 0.917 | 4.187 | 1.483 | 7.059 | 13.632 | 27.350 |
| MDS verify1 | — | 0.799 | 4.508 | 1.480 | 5.084 | 10.714 | 22.681 |
| HashPRG verify1 | — | 0.595 | 4.392 | 1.411 | 2.227 | 5.304 | 13.905 |
| SHAKE96 prove2 | 19.298 | 7.178 | 0.980 | 0.000 | 5.514 | 1.624 | 15.304 |
| MDS prove2 | 19.292 | 7.187 | 0.975 | 0.000 | 5.537 | 1.618 | 15.319 |
| HashPRG prove2 | 19.268 | 7.184 | 1.043 | 0.000 | 5.760 | 1.623 | 15.617 |
| SHAKE96 verify2 | — | 0.406 | 5.297 | 0.000 | 2.741 | 4.209 | 12.647 |
| MDS verify2 | — | 0.410 | 5.301 | 0.000 | 2.601 | 4.198 | 12.517 |
| HashPRG verify2 | — | 0.405 | 5.282 | 0.000 | 2.592 | 4.221 | 12.506 |

#### Communication-optimized merged wire fields in bytes

| Map and proof | GKR + carry | Packing | Response | Rows | Merkle | Other | Total | PCS subset |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 π1 | 18,256 | 2,064 | 13,392 | 15,200 | 11,056 | 1,712 | 61,680 | 41,288 |
| MDS π1 | 18,032 | 2,064 | 11,920 | 13,600 | 10,704 | 1,712 | 58,032 | 37,864 |
| HashPRG π1 | 15,760 | 2,064 | 8,608 | 9,600 | 10,016 | 1,712 | 47,760 | 29,864 |
| SHAKE96 π2 | 5,728 | 2,064 | 7,504 | 8,000 | 9,744 | 1,712 | 34,752 | 26,888 |
| MDS π2 | 5,728 | 2,064 | 7,504 | 8,000 | 9,840 | 1,712 | 34,848 | 26,984 |
| HashPRG π2 | 5,728 | 2,064 | 7,504 | 8,000 | 9,712 | 1,712 | 34,720 | 26,856 |

## Default profile

Only the mapping switch changes. All three maps use the original commitment layout, separate reductions and the same 84-query PCS parameters.

### Default split

| Map | P1 ms | V1 ms | π₁ B | P2 ms | V2 ms | π₂ B | Both proofs B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 53.291 | 18.952 | 81,472 | 11.450 | 6.282 | 45,184 | 126,640 |
| MDS | 40.250 | 15.731 | 75,440 | 11.411 | 6.265 | 45,232 | 120,736 |
| HashPRG | 19.002 | 10.559 | 63,936 | 11.581 | 6.223 | 45,104 | 109,104 |

| Map | Request ms | BlindEval ms | Finalize ms | Online ms | Request B | Reply B | Online B | Full slot ms | Full slot B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 57.140 | 32.404 | 8.613 | 98.165 | 103,008 | 49,280 | 152,272 | 167.889 | 319,184 |
| MDS | 43.959 | 29.104 | 8.581 | 81.674 | 96,976 | 49,328 | 146,368 | 151.297 | 313,280 |
| HashPRG | 21.899 | 23.973 | 8.515 | 54.389 | 85,472 | 49,200 | 134,736 | 124.669 | 301,648 |

Preprocessing uses one fresh slot per trial.

| Map | Client ms | Server ms | Combined ms | Client → server B | Server → client B |
| --- | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 31.645 | 38.185 | 69.720 | 125,952 | 40,960 |
| MDS | 31.585 | 38.212 | 69.744 | 125,952 | 40,960 |
| HashPRG | 31.783 | 38.423 | 70.259 | 125,952 | 40,960 |

#### Default split stage times in ms

| Map and role | Prepare | Commit / parse | QFRS | Keccak / joint | Tree | Backend | Proof total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 prove1 | 2.310 | 5.504 | 2.205 | 18.211 | 20.828 | 6.540 | 53.291 |
| MDS prove1 | 2.192 | 4.859 | 2.131 | 13.119 | 15.216 | 4.946 | 40.250 |
| HashPRG prove1 | 1.480 | 3.660 | 2.054 | 4.122 | 6.968 | 2.144 | 19.002 |
| SHAKE96 verify1 | — | 0.799 | 2.252 | 1.424 | 8.668 | 5.793 | 18.952 |
| MDS verify1 | — | 0.701 | 2.253 | 1.416 | 6.641 | 4.687 | 15.731 |
| HashPRG verify1 | — | 0.517 | 2.070 | 1.374 | 3.861 | 2.716 | 10.559 |
| SHAKE96 prove2 | 0.344 | 3.098 | 0.980 | 0.000 | 5.579 | 1.802 | 11.450 |
| MDS prove2 | 0.344 | 3.106 | 0.979 | 0.000 | 5.521 | 1.809 | 11.411 |
| HashPRG prove2 | 0.328 | 3.098 | 0.983 | 0.000 | 5.681 | 1.796 | 11.581 |
| SHAKE96 verify2 | — | 0.456 | 1.015 | 0.000 | 2.601 | 2.213 | 6.282 |
| MDS verify2 | — | 0.458 | 0.991 | 0.000 | 2.597 | 2.209 | 6.265 |
| HashPRG verify2 | — | 0.463 | 0.980 | 0.000 | 2.577 | 2.206 | 6.223 |

#### Default split wire fields in bytes

| Map and proof | GKR + carry | Packing | Response | Rows | Merkle | Other | Total | PCS subset |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 π1 | 23,152 | 2,064 | 15,600 | 26,880 | 10,976 | 2,800 | 81,472 | 56,184 |
| MDS π1 | 22,496 | 2,064 | 15,600 | 21,504 | 10,976 | 2,800 | 75,440 | 50,808 |
| HashPRG π1 | 20,336 | 2,064 | 15,600 | 12,096 | 11,040 | 2,800 | 63,936 | 41,464 |
| SHAKE96 π2 | 5,728 | 2,064 | 15,600 | 8,064 | 10,928 | 2,800 | 45,184 | 37,320 |
| MDS π2 | 5,728 | 2,064 | 15,600 | 8,064 | 10,976 | 2,800 | 45,232 | 37,368 |
| HashPRG π2 | 5,728 | 2,064 | 15,600 | 8,064 | 10,848 | 2,800 | 45,104 | 37,240 |

### Default merged

| Map | P1 ms | V1 ms | π₁ B | P2 ms | V2 ms | π₂ B | Both proofs B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 53.413 | 33.350 | 81,392 | 11.528 | 10.699 | 45,168 | 126,704 |
| MDS | 40.206 | 30.119 | 75,488 | 11.490 | 10.845 | 45,168 | 120,688 |
| HashPRG | 18.892 | 25.228 | 63,840 | 11.709 | 10.835 | 45,200 | 109,008 |

| Map | Request ms | BlindEval ms | Finalize ms | Online ms | Request B | Reply B | Online B | Full slot ms | Full slot B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 | 82.035 | 68.917 | 12.844 | 163.599 | 228,848 | 90,224 | 319,216 | 163.599 | 319,216 |
| MDS | 68.644 | 65.663 | 12.992 | 147.293 | 222,944 | 90,224 | 313,200 | 147.293 | 313,200 |
| HashPRG | 46.792 | 60.420 | 12.956 | 120.359 | 211,296 | 90,256 | 301,520 | 120.359 | 301,520 |

The merged protocol uses one request and one response. All slot work is online.

#### Default merged stage times in ms

| Map and role | Prepare | Commit / parse | QFRS | Keccak / joint | Tree | Backend | Proof total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 prove1 | 24.928 | 5.600 | 2.117 | 18.236 | 20.848 | 6.533 | 53.413 |
| MDS prove1 | 24.787 | 4.904 | 2.083 | 13.123 | 15.150 | 4.955 | 40.206 |
| HashPRG prove1 | 24.408 | 3.740 | 1.955 | 4.084 | 6.954 | 2.140 | 18.892 |
| SHAKE96 verify1 | — | 1.189 | 16.427 | 1.409 | 8.524 | 5.788 | 33.350 |
| MDS verify1 | — | 1.041 | 16.493 | 1.409 | 6.495 | 4.687 | 30.119 |
| HashPRG verify1 | — | 0.863 | 16.556 | 1.356 | 3.763 | 2.704 | 25.228 |
| SHAKE96 prove2 | 19.364 | 3.203 | 0.975 | 0.000 | 5.557 | 1.782 | 11.528 |
| MDS prove2 | 19.365 | 3.205 | 0.983 | 0.000 | 5.507 | 1.792 | 11.490 |
| HashPRG prove2 | 19.317 | 3.195 | 0.985 | 0.000 | 5.730 | 1.791 | 11.709 |
| SHAKE96 verify2 | — | 0.565 | 5.322 | 0.000 | 2.604 | 2.209 | 10.699 |
| MDS verify2 | — | 0.560 | 5.325 | 0.000 | 2.753 | 2.207 | 10.845 |
| HashPRG verify2 | — | 0.567 | 5.319 | 0.000 | 2.749 | 2.206 | 10.835 |

#### Default merged wire fields in bytes

| Map and proof | GKR + carry | Packing | Response | Rows | Merkle | Other | Total | PCS subset |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE96 π1 | 23,152 | 2,064 | 15,600 | 26,880 | 10,896 | 2,800 | 81,392 | 56,104 |
| MDS π1 | 22,496 | 2,064 | 15,600 | 21,504 | 11,024 | 2,800 | 75,488 | 50,856 |
| HashPRG π1 | 20,336 | 2,064 | 15,600 | 12,096 | 10,944 | 2,800 | 63,840 | 41,368 |
| SHAKE96 π2 | 5,728 | 2,064 | 15,600 | 8,064 | 10,912 | 2,800 | 45,168 | 37,304 |
| MDS π2 | 5,728 | 2,064 | 15,600 | 8,064 | 10,912 | 2,800 | 45,168 | 37,304 |
| HashPRG π2 | 5,728 | 2,064 | 15,600 | 8,064 | 10,944 | 2,800 | 45,200 | 37,336 |

## Mapping and proof

The input is the raw 16-byte message. SHAKE256 produces 2,560 bytes, or 20,480 bits. Decode each byte low nibble first. For a nibble with bits in increasing significance, use `b0 + b1 − b2 − b3`. The first 2,560 CBD(2) coefficients form five polynomials `s`. The remaining 2,560 form five polynomials `e`. Coefficients are in polynomial-major order.

The ring is `Z_q[X]/(X^512 + 1)` with `q = 2^64 − 2^32 + 1`. Compute `H_A(x) = A s + e` in column-vector notation. Use the existing authenticated first 32-byte setup seed for `A` with the separate byte prefix `Beasley-QFRS-v1/HashPRG-CBD2/A\0`, including one final zero byte. Read SHAKE256 output as little-endian 64-bit words and reject words at least q. Fill the 5 × 5 matrix in row-major order. The same matrix is reused for that setup. The setup size and raw message lengths stay unchanged.

The request adds this result to the existing blinded ring vector. The public projection applies the QFRS adjoint of A to the first half of the SHAKE bits and the identity to the second. Each coefficient weight w expands to `[w,w,−w,−w]`. The proof binds these coefficients to the existing SHAKE trace. The client never sends a separate `s` or `e`. Five Keccak block axes suffice with the packed layouts. The original layout uses six so that the 11 wire axes and block axes can cover a paired tree of depth 17.

The proof transcript, slot identifier and local state bindings use separate HashPRG domains. Switching maps changes token semantics. Both parties and public verifiers must use the same build. Use separate application keys, ledgers and token namespaces for different mappings.

Theorem 3 in LeOPaRd models the entire function H as a random oracle. [LeOPaRd, p. 24](https://opencryptology.org/2024/1615.pdf#page=24) Here the short SHAKE stream can be recomputed from a known input, and the expansion is public and deterministic. A proof for an MLWE generator with hidden input alone would leave that composition unjustified. The branch makes no claim that the random-oracle reduction transfers to this map.

## Reproduction

- Hardware and toolchain were an AMD EPYC 9634 on Sphere w0, logical CPU 20, Rust 1.95.0, `-C target-cpu=native` and OpenSSL 3.5.5. Each benchmark process checked its CPU affinity. All benchmark commands ran serially.
- The controls used an unmodified export of [main at 98d3d04](https://github.com/LatticeProofs/Beasley/commit/98d3d043f31ddb343ece63d235f6280b3137c7e9). The experiment used [HashPRG at 8a4c7f8](https://github.com/LatticeProofs/Beasley/commit/8a4c7f819c483a7dfc957dfadba39624aa0a309c). Both used the same pinned Longfellow source and patch.
- Each of 12 configurations had three groups of two warmups and ten measured runs. The three maps rotated order across groups. Each trial generated fresh setup, key, slot and input and checked public verification and `Finalize == Eval`. The CSV files contain only profile labels, CPU index, trial or statistic labels, timings and sizes.
- All 18 HashPRG layout, PCS and GKR combinations passed split and merged demos and the fixed-key token comparison. The default and optimized builds for each map also passed component and protocol tests. The six builds passed 180 cross-build rejection checks. The unmodified controls verified eight legacy exchanges produced by this branch and returned matching tokens.

Run from the HashPRG checkout. Use a new worktree path and results directory. The original directory can also be an existing checkout at the pinned revision.

```bash
git worktree add --detach ../Beasley-original 98d3d043f31ddb343ece63d235f6280b3137c7e9
python3 -I -B scripts/check_profiles.py
bash run.sh --hash-prg test
bash run.sh --hash-prg --joint-mask --tuned --aligned test
python3 -I -B scripts/hash_prg_bench.py --cpu 20 --original ../Beasley-original --out build/hash-prg-comparison
```

Use `--summarize-only` with the same output directory to validate and summarize the existing batches. The complete fresh benchmark includes 360 measured trials and 72 warmups.
