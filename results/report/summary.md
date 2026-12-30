# Beasley measurements

Each row summarizes 10 verified trials. Times are in milliseconds. Sizes are in KiB (1,024 bytes), excluding transport framing. Each statistic uses the original observations before rounding.

## Table 1, Beasley rows

| preset | m | client_ms | blindeval_ms | total_kib |
| --- | --- | --- | --- | --- |
| B2-256 | 5 | 121.33 | 75.40 | 179.56 |
| B2-256 | 6 | 138.41 | 88.59 | 197.52 |
| Q64-256 | 9 | 411.32 | 181.76 | 321.34 |
| Q64-256 | 11 | 513.09 | 243.75 | 372.92 |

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
| B2-256 | 5 | JointAligned | 97.98 | 75.40 | 23.35 | 56.95 | 34.80 | 100.95 | 179.56 |
| B2-256 | 6 | JointAligned | 108.10 | 88.59 | 30.31 | 58.05 | 35.41 | 110.05 | 197.52 |
| Q64-256 | 9 | JointAligned | 370.65 | 181.76 | 40.67 | 70.25 | 37.41 | 148.63 | 321.34 |
| Q64-256 | 9 | Separate | 265.52 | 197.86 | 40.52 | 76.91 | 37.39 | 155.28 | 328.08 |
| Q64-256 | 11 | JointAligned | 460.90 | 243.75 | 52.18 | 73.98 | 39.11 | 170.17 | 372.92 |
| Q64-256 | 11 | Separate | 337.26 | 237.16 | 52.43 | 80.88 | 39.03 | 177.06 | 379.95 |

The total is the median of request plus response within each trial. Component medians can sum to a different value.

## Phase measurements and derived values

| metric | value |
| --- | --- |
| B2-256.m5.prove1_ms | 91.96 |
| B2-256.m5.verify1_ms | 38.24 |
| B2-256.m5.lattice_ms | 3.01 |
| B2-256.m5.prove2_ms | 34.59 |
| B2-256.m5.verify2_ms | 22.08 |
| B2-256.m5.semi_blindeval_ms | 41.31 |
| B2-256.m5.semi_total_kib | 144.84 |
| B2-256.m5.eval_ms | 1.59 |
| B2-256.m5.client_hours_per_million | 33.7 |
| B2-256.m5.gib_per_million | 171.2 |
| Q64-256.m9.total_kib_change_pct | -2.1 |
| Q64-256.m9.request_ms_change_pct | 39.6 |
| Q64-256.m9.pi1_kib_change_pct | -8.7 |
| Q64-256.m9.estimated_online_kib_excluding_slot_id | 178.86 |
| Q64-256.m11.estimated_online_kib_excluding_slot_id | 198.38 |

Percentage changes compare JointAligned with Separate at rank 9, relative to Separate. The million-query estimates scale the rank-5 client time and total communication linearly. Split estimates subtract the commitment and server vector, then add the 16-byte masked input. The split protocol is not timed.
