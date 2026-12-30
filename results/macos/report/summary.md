# Beasley measurements

Each row summarizes 10 verified trials. Times are in milliseconds. Sizes are in KiB (1,024 bytes), excluding transport framing. Each statistic uses the original observations before rounding.

## Table 1, Beasley rows

| preset | m | client_ms | blindeval_ms | total_kib |
| --- | --- | --- | --- | --- |
| B2-256 | 5 | 32.01 | 17.78 | 179.70 |
| B2-256 | 6 | 37.48 | 20.15 | 197.56 |
| Q64-256 | 9 | 90.82 | 44.14 | 321.25 |
| Q64-256 | 11 | 110.88 | 55.86 | 373.31 |

JointAligned uses one request and one reply. Client time is the sum of the Request and Finalize medians. Server time is the BlindEval median.

## Table 3, raw payloads

| preset | m | raw_request_kib | raw_response_kib | pk_kib |
| --- | --- | --- | --- | --- |
| B2-256 | 5 | 44.00 | 44.00 | 60.03 |
| B2-256 | 6 | 52.00 | 52.00 | 72.03 |
| Q64-256 | 9 | 78.38 | 135.38 | 10.72 |
| Q64-256 | 11 | 96.19 | 163.88 | 14.28 |

The raw payloads exclude proofs. The public key excludes the 64 bytes of public seeds.

## Table 5, single-core protocol

| preset | m | schedule | request_ms | blindeval_ms | finalize_ms | pi1_kib | pi2_kib | request_kib | total_kib |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| B2-256 | 5 | JointAligned | 28.88 | 17.78 | 3.13 | 56.81 | 34.81 | 100.81 | 179.70 |
| B2-256 | 6 | JointAligned | 33.72 | 20.15 | 3.76 | 58.25 | 35.45 | 110.25 | 197.56 |
| Q64-256 | 9 | JointAligned | 83.63 | 44.14 | 7.19 | 70.36 | 37.19 | 148.73 | 321.25 |
| Q64-256 | 9 | Separate | 81.32 | 45.65 | 7.34 | 77.00 | 37.36 | 155.38 | 327.98 |
| Q64-256 | 11 | JointAligned | 102.06 | 55.86 | 8.82 | 74.00 | 39.25 | 170.19 | 373.31 |
| Q64-256 | 11 | Separate | 96.24 | 53.94 | 8.79 | 80.88 | 38.94 | 177.06 | 379.84 |

The total is the median of request plus response within each trial. Component medians can sum to a different value.

## Phase measurements and derived values

| metric | value |
| --- | --- |
| B2-256.m5.prove1_ms | 28.27 |
| B2-256.m5.verify1_ms | 6.07 |
| B2-256.m5.lattice_ms | 0.40 |
| B2-256.m5.prove2_ms | 11.32 |
| B2-256.m5.verify2_ms | 2.94 |
| B2-256.m5.semi_blindeval_ms | 6.44 |
| B2-256.m5.semi_total_kib | 144.86 |
| B2-256.m5.eval_ms | 0.28 |
| B2-256.m5.setup_ms | 2.42 |
| B2-256.m5.keygen_ms | 0.34 |
| B2-256.m5.client_hours_per_million | 8.9 |
| B2-256.m5.gib_per_million | 171.4 |
| Q64-256.m9.total_kib_change_pct | -2.1 |
| Q64-256.m9.request_ms_change_pct | 2.8 |
| Q64-256.m9.pi1_kib_change_pct | -8.6 |
| Q64-256.m9.estimated_online_kib_excluding_slot_id | 178.77 |
| Q64-256.m11.estimated_online_kib_excluding_slot_id | 198.77 |

Setup expands both commitment keys and prepares their transforms. Setup and KeyGen are measured separately from online phases. Percentage changes compare JointAligned with Separate at rank 9, relative to Separate. The million-query estimates scale the rank-5 client time and total communication linearly. Split estimates subtract the commitment and server vector, then add the 16-byte masked input. The split protocol is not timed.
