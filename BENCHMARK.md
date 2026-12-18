# Beasley single-core measurements

This page covers the original profiles. See [the branch acceptance report](ACCEPTANCE.md) for the new experiments, commands and results.

Measured 17 December 2026 on one logical CPU of an AMD EPYC 9634. Each of the eight groups uses 3 warmups and 30 measured trials. The controller and every role run sequentially on CPU 20. Each Rust process checks its singleton CPU mask. The release binaries use Rust 1.95.0, native instructions, glibc and OpenSSL 3.5.5. See [reproduction commands](README.md) and the raw data below.

Every trial uses fresh setup, key generation, blinding, masks and a random 16-byte input. Split mode samples that input after both offline commands. Each trial passed public verification of both proofs and gave the same 16-byte token as direct Eval for that mapping. The two mappings define different functions. Both modes retain masked proofs. These checks establish functional results only. The custom proof composition and the two message schedules still need independent security analysis.

## Latency

Wall time in milliseconds. Each cell is the median of a per-trial measurement or sum. The p95 is the 29th ordered observation. Do not add medians from separate columns. Online client time includes Request and Finalize. Online server time includes verification of NIZK1, evaluation and generation of NIZK2. Finalize verifies NIZK2. One slot includes all per-request work. First use adds setup and key generation. Standalone Eval and public verification are separate controls. Transport delay and bandwidth are excluded.

* Cold starts a fresh process for every command. The clock starts before spawn and stops on process exit. This includes reading local state, checking public files, durable replay markers and writing packets. Linux page caches were left enabled.
* Resident starts two fresh workers for each trial and times each call through its DONE response, including startup on each party's first call and excluding shutdown. The client retains state in process between steps.
* Split spends one offline RTT and one online RTT. Merged uses one RTT and includes all preparation online. It has no precomputed slot or offline matrix file. The server chooses v after seeing the request. This changes the order of messages and the security argument.

| Flow / map / process | Offline | Client | Server | Online | Online p95 | Slot | Slot p95 | First use |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| split / SHAKE96 / cold | 78.96 | 76.28 | 38.49 | 114.52 | 116.11 | 193.77 | 195.63 | 209.88 |
| merged / SHAKE96 / cold | 0.00 | 102.69 | 69.53 | 172.39 | 173.62 | 172.39 | 173.62 | 188.47 |
| split / MDS / cold | 79.00 | 63.24 | 35.28 | 98.55 | 101.87 | 177.56 | 181.46 | 193.66 |
| merged / MDS / cold | 0.00 | 88.47 | 65.83 | 154.70 | 155.79 | 154.70 | 155.79 | 170.81 |
| split / SHAKE96 / resident | 69.59 | 65.95 | 32.38 | 98.31 | 99.01 | 167.91 | 168.83 | 184.05 |
| merged / SHAKE96 / resident | 0.00 | 94.87 | 68.52 | 163.53 | 164.31 | 163.53 | 164.31 | 179.65 |
| split / MDS / resident | 69.32 | 52.65 | 29.15 | 81.79 | 82.07 | 151.04 | 152.27 | 167.07 |
| merged / MDS / resident | 0.00 | 81.73 | 65.51 | 147.24 | 148.46 | 147.24 | 148.46 | 163.62 |

| Flow / map / process | Request | BlindEval | Finalize | Client p95 | Server p95 | Online CPU ms | Peak KiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| split / SHAKE96 / cold | 62.97 | 38.49 | 13.23 | 77.10 | 39.42 | 112.17 | 46,932 |
| merged / SHAKE96 / cold | 83.39 | 69.53 | 19.04 | 103.51 | 70.44 | 170.20 | 50,380 |
| split / MDS / cold | 49.82 | 35.28 | 13.33 | 64.78 | 36.05 | 96.07 | 37,456 |
| merged / MDS / cold | 69.51 | 65.83 | 18.96 | 89.81 | 66.84 | 152.62 | 39,874 |
| split / SHAKE96 / resident | 57.32 | 32.38 | 8.63 | 66.48 | 32.59 | 96.56 | 50,950 |
| merged / SHAKE96 / resident | 82.04 | 68.52 | 12.84 | 95.48 | 69.37 | 161.56 | 49,964 |
| split / MDS / resident | 44.04 | 29.15 | 8.60 | 52.87 | 29.32 | 80.12 | 41,708 |
| merged / MDS / resident | 68.73 | 65.51 | 13.00 | 82.64 | 66.04 | 145.28 | 40,432 |

Peak KiB is the largest process high-water mark observed among the online commands in each trial. A resident worker can reach its peak during preprocessing. Proof timers below sum internal instrumented stages. They overlap the role times above.

| Flow / map / process | Prove 1 | Verify 1 | Prove 2 | Verify 2 | Setup | Keygen | Eval | Public verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| split / SHAKE96 / cold | 55.02 | 20.63 | 12.09 | 7.43 | 3.33 | 12.81 | 15.90 | 47.71 |
| merged / SHAKE96 / cold | 53.49 | 33.12 | 11.54 | 13.22 | 3.29 | 12.97 | 15.63 | 47.42 |
| split / MDS / cold | 42.03 | 17.62 | 12.11 | 7.58 | 3.22 | 12.75 | 15.90 | 44.53 |
| merged / MDS / cold | 40.21 | 29.66 | 11.48 | 13.19 | 3.17 | 13.09 | 15.90 | 44.17 |
| split / SHAKE96 / resident | 53.33 | 18.92 | 11.46 | 6.29 | 3.32 | 12.82 | 16.10 | 47.94 |
| merged / SHAKE96 / resident | 53.48 | 33.05 | 11.53 | 10.69 | 3.30 | 12.91 | 16.10 | 47.57 |
| split / MDS / resident | 40.22 | 15.75 | 11.41 | 6.26 | 3.22 | 12.66 | 16.25 | 44.39 |
| merged / MDS / resident | 40.25 | 30.02 | 11.49 | 10.83 | 3.18 | 13.00 | 16.34 | 44.13 |

### Split preprocessing and reads

| Flow / map / process | Pre-client | Pre-server | Offline | Offline p95 | Peak KiB |
|---|---:|---:|---:|---:|---:|
| split / SHAKE96 / cold | 36.38 | 42.55 | 78.96 | 79.74 | 26,420 |
| split / MDS / cold | 36.15 | 42.91 | 79.00 | 80.09 | 27,304 |
| split / SHAKE96 / resident | 31.72 | 37.90 | 69.59 | 70.31 | 17,082 |
| split / MDS / resident | 31.38 | 38.02 | 69.32 | 70.32 | 16,958 |

Cold split preprocessing writes a 4,776,064-byte public matrix file per party. Request, BlindEval and Finalize read 3,547,232, 4,776,064 and 1,433,664 bytes respectively. The load times below include opening, reading and checking the segments. The private pending records occupy 154,016 and 172,768 bytes. Client state before Finalize occupies 168,240 bytes in split mode and 1,328 bytes in merged mode. These are local files.

| Flow / map / process | Client write | Server write | Request load | BlindEval load | Finalize load | Online load |
|---|---:|---:|---:|---:|---:|---:|
| split / SHAKE96 / cold | 2.95 | 2.67 | 1.59 | 2.14 | 0.71 | 4.45 |
| split / MDS / cold | 3.09 | 2.68 | 1.78 | 2.39 | 0.81 | 4.99 |

## Serialized communication

All counts are bytes. The public key includes 96 bytes of setup. First use transmits the 61,568-byte public key once. No secret keys, matrix files, local states, output tokens or transport headers are counted. Split preprocessing sends 125,952 bytes from the client and 40,960 bytes back. All 166,912 offline bytes are payload. Merged has zero offline communication.

PCS includes the root, Polygero response, opened rows, nonces, frontier count and Merkle hashes. Other proof bytes include the format tag, fingerprints, masked GKR and carry messages, packing data and seal. Non-PCS is other proof plus payload. The number of Merkle hashes varies. Medians of the two packet sizes need not sum to the median exchange.

| Flow / map / process | Online PCS | Other proof | Payload | Online non-PCS | Online total | Online p95 | Slot total | First use |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| split / SHAKE96 / cold | 93,392 | 33,152 | 25,632 | 58,784 | 152,176 | 152,976 | 319,088 | 380,656 |
| merged / SHAKE96 / cold | 93,408 | 33,152 | 192,512 | 225,664 | 319,072 | 319,824 | 319,072 | 380,640 |
| split / MDS / cold | 88,208 | 32,496 | 25,632 | 58,128 | 146,336 | 146,976 | 313,248 | 374,816 |
| merged / MDS / cold | 88,368 | 32,496 | 192,512 | 225,008 | 313,376 | 313,888 | 313,376 | 374,944 |
| split / SHAKE96 / resident | 93,536 | 33,152 | 25,632 | 58,784 | 152,320 | 152,976 | 319,232 | 380,800 |
| merged / SHAKE96 / resident | 93,584 | 33,152 | 192,512 | 225,664 | 319,248 | 319,728 | 319,248 | 380,816 |
| split / MDS / resident | 88,256 | 32,496 | 25,632 | 58,128 | 146,384 | 146,816 | 313,296 | 374,864 |
| merged / MDS / resident | 88,096 | 32,496 | 192,512 | 225,008 | 313,104 | 313,632 | 313,104 | 374,672 |

### Cold packets by direction

| Flow / map | Packet | PCS | Other proof | Proof | Payload | Packet total |
|---|---:|---:|---:|---:|---:|---:|
| split / SHAKE96 | request | 56,104 | 25,288 | 81,392 | 21,536 | 102,928 |
| split / SHAKE96 | response | 37,304 | 7,864 | 45,168 | 4,096 | 49,264 |
| merged / SHAKE96 | request | 56,072 | 25,288 | 81,360 | 147,456 | 228,816 |
| merged / SHAKE96 | response | 37,304 | 7,864 | 45,168 | 45,056 | 90,224 |
| split / MDS | request | 50,824 | 24,632 | 75,456 | 21,536 | 96,992 |
| split / MDS | response | 37,304 | 7,864 | 45,168 | 4,096 | 49,264 |
| merged / MDS | request | 50,984 | 24,632 | 75,616 | 147,456 | 223,072 |
| merged / MDS | response | 37,432 | 7,864 | 45,296 | 45,056 | 90,352 |

### Accounting for the reduction

1. In split mode 23,552 input-independent bytes of d_x move to preprocessing. The online request contains a 32-byte slot identifier, 20,480 bytes of C_x and 1,024 bytes of d_x before the proof. The reply carries 4,096 bytes of u before its proof. Merged sends all ring elements once and omits the slot identifier. Its fixed payload is 192,512 bytes, exactly 32 fewer than a complete split exchange.
2. The compact codec omits 84 fixed zero evaluations and two reconstructed rows of 84 field elements per proof. At 16 bytes per element this saves 4,032 bytes on each side.
3. The masked quadratic reductions save one 16-byte element per round. There are 646 or 627 client rounds (24 × 19 plus 190 or 171 tree rounds) and 153 server rounds. The smaller pad budget also removes two client rows, saving 2,688 bytes. Together these changes save 23,536 bytes per SHAKE96 slot or 23,232 per MDS slot before variation in Merkle hashes.

The MDS split mode gives the smallest online median in this experiment. Merging reduces total local work and removes the offline round, at the cost of doing the preparation after the input arrives. The observed difference in total wire bytes between modes includes Merkle variation.

## Measurements by group

| Flow / map / process | Trials | Statistics | Environment and hashes |
|---|---:|---:|---:|
| split / SHAKE96 / cold | [samples.csv](benchmark/cold-samples.csv) | [summary.csv](benchmark/cold-summary.csv) | [environment.json](benchmark/cold-environment.json) |
| merged / SHAKE96 / cold | [samples.csv](benchmark/merged-cold-samples.csv) | [summary.csv](benchmark/merged-cold-summary.csv) | [environment.json](benchmark/merged-cold-environment.json) |
| split / MDS / cold | [samples.csv](benchmark/mds-cold-samples.csv) | [summary.csv](benchmark/mds-cold-summary.csv) | [environment.json](benchmark/mds-cold-environment.json) |
| merged / MDS / cold | [samples.csv](benchmark/merged-mds-cold-samples.csv) | [summary.csv](benchmark/merged-mds-cold-summary.csv) | [environment.json](benchmark/merged-mds-cold-environment.json) |
| split / SHAKE96 / resident | [samples.csv](benchmark/samples.csv) | [summary.csv](benchmark/summary.csv) | [environment.json](benchmark/environment.json) |
| merged / SHAKE96 / resident | [samples.csv](benchmark/merged-samples.csv) | [summary.csv](benchmark/merged-summary.csv) | [environment.json](benchmark/merged-environment.json) |
| split / MDS / resident | [samples.csv](benchmark/mds-samples.csv) | [summary.csv](benchmark/mds-summary.csv) | [environment.json](benchmark/mds-environment.json) |
| merged / MDS / resident | [samples.csv](benchmark/merged-mds-samples.csv) | [summary.csv](benchmark/merged-mds-summary.csv) | [environment.json](benchmark/merged-mds-environment.json) |
