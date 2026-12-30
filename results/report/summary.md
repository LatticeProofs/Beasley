# Beasley measurements

Each row summarizes 10 verified trials. Times are in milliseconds. Sizes are in KiB (1,024 bytes), excluding transport framing. Each statistic uses the original observations before rounding.

## Table 1, Beasley rows

| preset | m | client_ms | blindeval_ms | total_kib |
| --- | --- | --- | --- | --- |
| B2-256 | 5 | 56.38 | 33.94 | 179.50 |
| B2-256 | 6 | 64.05 | 38.45 | 197.58 |
| Q64-256 | 9 | 167.10 | 94.97 | 321.19 |
| Q64-256 | 11 | 209.26 | 119.33 | 373.19 |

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
| B2-256 | 5 | JointAligned | 47.84 | 33.94 | 8.54 | 56.78 | 34.70 | 100.78 | 179.50 |
| B2-256 | 6 | JointAligned | 54.05 | 38.45 | 10.00 | 58.34 | 35.45 | 110.34 | 197.58 |
| Q64-256 | 9 | JointAligned | 148.22 | 94.97 | 18.89 | 70.19 | 37.31 | 148.56 | 321.19 |
| Q64-256 | 9 | Separate | 146.14 | 94.83 | 18.74 | 76.83 | 37.33 | 155.20 | 327.91 |
| Q64-256 | 11 | JointAligned | 186.08 | 119.33 | 23.18 | 74.02 | 39.09 | 170.20 | 373.19 |
| Q64-256 | 11 | Separate | 188.22 | 118.96 | 23.06 | 80.83 | 39.09 | 177.02 | 380.11 |

The total is the median of request plus response within each trial. Component medians can sum to a different value.

## Phase measurements and derived values

| metric | value |
| --- | --- |
| B2-256.m5.prove1_ms | 45.04 |
| B2-256.m5.verify1_ms | 15.01 |
| B2-256.m5.lattice_ms | 0.85 |
| B2-256.m5.prove2_ms | 18.02 |
| B2-256.m5.verify2_ms | 7.35 |
| B2-256.m5.semi_blindeval_ms | 15.90 |
| B2-256.m5.semi_total_kib | 144.81 |
| B2-256.m5.eval_ms | 1.53 |
| B2-256.m5.setup_ms | 14.20 |
| B2-256.m5.keygen_ms | 0.58 |
| B2-256.m5.client_hours_per_million | 15.7 |
| B2-256.m5.gib_per_million | 171.2 |
| Q64-256.m9.total_kib_change_pct | -2.0 |
| Q64-256.m9.request_ms_change_pct | 1.4 |
| Q64-256.m9.pi1_kib_change_pct | -8.6 |
| Q64-256.m9.estimated_online_kib_excluding_slot_id | 178.70 |
| Q64-256.m11.estimated_online_kib_excluding_slot_id | 198.64 |

Setup expands both commitment keys and prepares their transforms. Setup and KeyGen are measured separately from online phases. Percentage changes compare JointAligned with Separate at rank 9, relative to Separate. The million-query estimates scale the rank-5 client time and total communication linearly. Split estimates subtract the commitment and server vector, then add the 16-byte masked input. The split protocol is not timed.
