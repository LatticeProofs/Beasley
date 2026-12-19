# Communication experiments and acceptance results

**Functional checks passed. Cryptographic review remains open.** This branch keeps the default protocol and adds five opt-in changes. Compare against the fresh baseline below. The measurements in [BENCHMARK.md](BENCHMARK.md) describe the earlier default run.

The **ABCDE** configuration gave the smallest proof pair in the 30-trial cold split comparison. For **MDS**, ABCDE reduced the median proof pair by **23.0%** to **92,960 B** and cut total bytes by **41.5%**. Online time increased by 18.11 ms. For **SHAKE96**, ABCDE reduced the median proof pair by **23.9%** to **96,432 B** and cut total bytes by **41.5%**. Online time increased by 29.46 ms.

| Cold split | Proof pair, B | Slot, B | Online, ms | Full slot, ms |
|---|---:|---:|---:|---:|
| MDS baseline → ABCDE | 120,720 → 92,960 | 313,264 → 183,120 | 97.97 → 116.08 | 176.90 → 159.40 |
| SHAKE96 baseline → ABCDE | 126,656 → 96,432 | 319,200 → 186,592 | 114.87 → 144.33 | 194.08 → 187.59 |

## Reproduce

Follow the [Linux build prerequisites](README.md#run-a-complete-exchange). Use an available logical CPU, a fresh output directory and synthetic inputs. Run timing experiments sequentially without competing work.

```bash
# MDS, AB and ABCDE. Omit --mds for SHAKE96.
bash run.sh --mds --joint-mask demo
bash run.sh --mds --joint-mask --tuned --aligned demo
bash run.sh --mds --joint-mask --tuned --aligned demo --merged

# Check parameters, build and test every profile, then check all ordered build pairs.
CPU=20 bash scripts/acceptance.sh test
python3 -I -B tests/profile_compatibility.py 20

# Run the 30 benchmark groups and export the three communication CSVs.
CPU=20 bash scripts/acceptance.sh bench runs/fresh
```

Use identical options for all parties and the verifier. Put build switches before the command and `--merged` or `--cold` after it. To time only the smallest MDS profile, run

```bash
taskset -c 20 bash run.sh --mds --joint-mask --tuned --aligned bench \
    --cold --cpu 20 --warmup 3 --samples 30 --out runs/one
```

## What changed

| ID | Option | Effect |
|---|---|---|
| A | `--packed` | Pack 20 sign planes in one ring polynomial. Keep the separate input commitment. |
| B | `--joint-mask` | Includes A. Bind a fresh private input pad in the packed commitment and transmit a 16-byte masked input. |
| C | `--tuned` | Select fixed Polygero parameters by role, map, layout and reduction. |
| D | `--joint-gkr` | Pair the client's product-tree and Keccak sumchecks at each overlapping layer. |
| E | `--aligned` | Includes D. Factor out the equality terms shared by both reductions. |

`AB` selects `--joint-mask` alone. `CDE` selects `--tuned --aligned` with the original payload. `ABCDE` selects `--joint-mask --tuned --aligned`. Changing the message map changes the function. Within one map, these five options preserve the direct Eval computation.

### A and B reduce payload

The [client relation](src/lattice.rs) uses 512 coefficients per ring element, each encoded in 8 bytes. A keeps the binary witnesses for the 20 sign planes and packs each coefficient as $M_j=\sum_{i=0}^{19}2^i U_{i,j}$. The commitment becomes $(A\rho,2^{20}B\rho+M)$, with five leading polynomials, one trailing polynomial and 11 ternary opening polynomials. The original uses 25 transmitted polynomials and 30 opening polynomials. The client checks 17 ring equations instead of 36.

B samples a private 128-bit $\sigma$ once per slot, adds $2^{20}\sigma_j$ to the first 128 packed coefficients and uses scale $2^{21}$ for the last matrix row. The online value is $b=x\oplus\sigma$. The projection uses $\sigma_i=b_i+(1-2b_i)x_i$ in the prime field and moves the public term to the target. This binds the same input bits used by SHAKE256. There is no separate $d_x$ or opening for it. The client now checks 11 ring equations.

| Layout | Offline request | Offline reply | Online request payload | Online reply payload | Split payload | Merged payload |
|---|---:|---:|---:|---:|---:|---:|
| Original | 125,952 | 40,960 | 21,536 | 4,096 | 192,544 | 192,512 |
| A | 48,128 | 40,960 | 21,536 | 4,096 | 114,720 | 114,688 |
| AB | 24,576 | 40,960 | 20,528 | 4,096 | 90,160 | 90,128 |

Every entry above counts payload bytes only. A saves 19 × 4,096 = 77,824 B. B saves a further 23,552 B offline and 1,008 B online. AB's split request carries a 32-byte slot identifier, 20,480 B for $C_x$ and 16 B for $b$ before the proof. Merged omits the identifier and sends all material in one exchange. C, D and E leave payload unchanged.

### C reduces PCS bytes

Both roles retain a single binary Longfellow opening. The default $(k,s,n,t)$ is $(349,12,2443,84)$. C pairs fewer queries with longer codewords and adjusts the masking parameter. ABCDE uses $(260,15,9733,50)$ for the MDS client, $(290,17,10985,50)$ for the SHAKE96 client and $(169,12,6159,50)$ for either server. See [the Rust table](src/mod.rs) and [the independent packet decoder](scripts/bench.py). The compact transport reconstructs three omitted field elements per query, saving 2,400 B per tuned proof compared with its own canonical encoding.

[The parameter checker](scripts/check_profiles.py) evaluates three integer inequalities from the pinned [Longfellow profile tool](https://github.com/longfellow-zk/longfellow-zk/blob/fde2947ad7d3b9a7ea603711da63739faf26ae21/rust/tools/src/bin/zk_tool/profiles.rs). With $T(c)=\binom{c}{t}/\binom{n}{t}$ the checks are

- $\binom{n}{k+2s+1}/2^{128(s+1)}\leq 2^{-130}$ for the rank bound.
- $T(\max(k+2s+1,2k+s)-1)\leq 2^{-130}$ for opening.
- $T(k+2s-1)\leq 2^{-260}$ for overlap.

All tuned profiles passed. Holding $s=12$, $n=7k$ and $t=84$ while changing $k$ can fail the rank check. The regression example $(383,12,2681,84)$ fails it and is excluded. These are sufficient numerical checks for specific PCS terms. They do not establish end-to-end security.

In a separate single-core pilot we varied the query count and recomputed the geometry for each choice. Going from 50 to 48 saved about 1.2 kB per proof pair at a cost of about 5.7 ms online for each map. We retained 50 queries as a size and latency compromise. The pilot used 12 measured trials per candidate on CPU 23. The published tables and CSVs below use only the final CPU 20 runs.

### D and E reduce client proof messages

[The paired sumcheck](src/joint.rs) combines the two claims with a fresh transcript challenge per paired layer. D uses three masked coefficients in an overlapping round in place of four separate coefficients. Unused tree dimensions receive an affine factor whose Boolean sum is one. The tree folds high bits first and leaves the selector last. The two terminal messages keep separate masks and feed a single weighted check.

E extracts the shared public equality factors for the first $\min(8,j-1)$ rounds of a paired layer of depth $j$. Those rounds transmit two coefficients. The other overlapping rounds still transmit three. D and E together remove 171 + 108 = 279 field elements for MDS (4,464 B) and 190 + 116 = 306 for SHAKE96 (4,896 B). Smaller pad counts can also change row counts and the PCS profile. Paired layer work is charged to the Keccak timer, so the tree timer alone cannot measure the change in total work.

## Cold split measurements

The following medians come from the same run. Proof bytes sum both NIZKs. PCS includes the commitment root, Polygero response, opened rows, nonces, frontier count and Merkle hashes. Other proof bytes cover the format, fingerprints, masked reductions, packing and seal. Offline bytes are entirely payload. The slot includes both exchanges and excludes the one-time 61,568-byte public key. The 96-byte setup is already included in that key.

### MDS

| Profile | Offline B | PCS B | Other proof B | Proof pair B | Online B | Slot B | Client ms | Server ms | Online ms | Slot ms |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| baseline | 166,912 | 88,224 | 32,496 | 120,720 | 146,352 | 313,264 | 62.83 | 34.90 | 97.97 | 176.90 |
| A | 89,088 | 88,192 | 32,496 | 120,688 | 146,320 | 235,408 | 58.00 | 31.78 | 89.94 | 136.52 |
| AB | 65,536 | 86,864 | 32,496 | 119,360 | 143,984 | 209,520 | 55.32 | 30.18 | 85.77 | 129.12 |
| ABC | 65,536 | 65,920 | 32,496 | 98,416 | 123,040 | 188,576 | 68.55 | 41.14 | 109.71 | 153.32 |
| ABCD | 65,536 | 65,200 | 29,760 | 94,960 | 119,584 | 185,120 | 75.99 | 41.50 | 117.28 | 160.68 |
| ABCDE | 65,536 | 64,928 | 28,032 | 92,960 | 117,584 | 183,120 | 75.10 | 40.89 | 116.08 | 159.40 |
| C | 166,912 | 66,784 | 32,496 | 99,280 | 124,912 | 291,824 | 76.86 | 46.87 | 123.80 | 202.59 |
| CD | 166,912 | 66,192 | 29,760 | 95,952 | 121,584 | 288,496 | 83.12 | 46.43 | 129.91 | 208.38 |
| CDE | 166,912 | 65,648 | 28,032 | 93,680 | 119,312 | 286,224 | 82.66 | 45.95 | 129.02 | 208.09 |

### SHAKE96

| Profile | Offline B | PCS B | Other proof B | Proof pair B | Online B | Slot B | Client ms | Server ms | Online ms | Slot ms |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| baseline | 166,912 | 93,504 | 33,152 | 126,656 | 152,288 | 319,200 | 76.12 | 38.58 | 114.87 | 194.08 |
| A | 89,088 | 92,144 | 33,152 | 125,296 | 150,928 | 240,016 | 71.63 | 34.85 | 106.74 | 153.40 |
| AB | 65,536 | 92,208 | 33,152 | 125,360 | 149,984 | 215,520 | 71.44 | 33.72 | 105.10 | 148.65 |
| ABC | 65,536 | 69,136 | 33,152 | 102,288 | 126,912 | 192,448 | 86.74 | 46.39 | 133.27 | 176.68 |
| ABCD | 65,536 | 68,656 | 30,112 | 98,768 | 123,392 | 188,928 | 99.38 | 45.99 | 145.64 | 188.57 |
| ABCDE | 65,536 | 68,176 | 28,256 | 96,432 | 121,056 | 186,592 | 98.71 | 45.63 | 144.33 | 187.59 |
| C | 166,912 | 69,968 | 33,152 | 103,120 | 128,752 | 295,664 | 93.18 | 52.81 | 146.24 | 225.13 |
| CD | 166,912 | 69,376 | 30,112 | 99,488 | 125,120 | 292,032 | 104.55 | 50.89 | 155.58 | 234.35 |
| CDE | 166,912 | 69,024 | 28,256 | 97,280 | 122,912 | 289,824 | 103.81 | 51.45 | 155.52 | 234.20 |

### Proof size in detail

The cold split tables report bytes. Entries are medians except where a percentile or maximum is specified. The pair median is calculated from complete exchanges. The separate proof medians can add up to a slightly different number because Merkle frontier lengths vary.

| Map | Profile | NIZK1 | NIZK2 | Pair | Pair p95 | Pair max | Request | Response |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| MDS | baseline | 75,440 | 45,328 | 120,720 | 121,184 | 121,408 | 96,976 | 49,424 |
| MDS | ABCDE | 58,176 | 34,784 | 92,960 | 93,552 | 93,680 | 78,704 | 38,880 |
| SHAKE96 | baseline | 81,472 | 45,152 | 126,656 | 127,472 | 127,504 | 103,008 | 49,248 |
| SHAKE96 | ABCDE | 61,664 | 34,800 | 96,432 | 97,168 | 97,168 | 82,192 | 38,896 |

| Map | Profile | PCS response | Opened rows | Nonces | Merkle hashes | Roots & counts | Masked GKR & carries | Packing | Tags, fingerprints & seals |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| MDS | baseline | 31,200 | 29,568 | 5,376 | 22,000 | 80 | 28,224 | 4,128 | 144 |
| MDS | ABCDE | 19,424 | 21,600 | 3,200 | 20,624 | 80 | 23,760 | 4,128 | 144 |
| SHAKE96 | baseline | 31,200 | 34,944 | 5,376 | 21,904 | 80 | 28,880 | 4,128 | 144 |
| SHAKE96 | ABCDE | 20,896 | 23,200 | 3,200 | 20,800 | 80 | 23,984 | 4,128 | 144 |

The first five numeric columns are PCS. Fewer queries save row openings and nonces. The longer codewords can increase the Merkle frontier. Fixed headers and packing remain in the proof.

## Split and merged schedules

Split uses one offline round trip and one online round trip. Merged uses one online round trip and does all preparation after receiving the input. Server preprocessing follows receipt of the full request in merged mode, which changes the security argument. Each row below uses ABCDE. The CSV files include matching baseline runs.

| Map | Schedule | Process | Offline ms | Client ms | Server ms | Online ms | Online p95 | Slot ms | Proof B | Online B | Slot B |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| MDS | split | cold | 43.47 | 75.10 | 40.89 | 116.08 | 120.41 | 159.40 | 92,960 | 117,584 | 183,120 |
| MDS | merged | cold | 0.00 | 83.74 | 61.95 | 145.58 | 150.70 | 145.58 | 92,944 | 183,072 | 183,072 |
| MDS | split | resident | 39.14 | 66.37 | 35.92 | 102.29 | 102.85 | 141.40 | 92,912 | 117,536 | 183,072 |
| MDS | merged | resident | 0.00 | 76.93 | 61.22 | 138.13 | 139.08 | 138.13 | 92,976 | 183,104 | 183,104 |
| SHAKE96 | split | cold | 43.36 | 98.71 | 45.63 | 144.33 | 148.46 | 187.59 | 96,432 | 121,056 | 186,592 |
| SHAKE96 | merged | cold | 0.00 | 107.06 | 67.26 | 174.04 | 180.95 | 174.04 | 96,512 | 186,640 | 186,640 |
| SHAKE96 | split | resident | 39.11 | 89.98 | 40.93 | 130.89 | 132.56 | 170.23 | 96,464 | 121,088 | 186,624 |
| SHAKE96 | merged | resident | 0.00 | 100.38 | 66.36 | 166.64 | 167.63 | 166.64 | 96,528 | 186,656 | 186,656 |

## Acceptance checks

- All 36 builds passed. The matrix covers two maps, three layouts, two PCS settings and three sumcheck schedules. The suites ran 1,488 Rust test executions and 21,120 expected CLI rejections, including malformed proof and payload cases. They also exercised two-process replay races, independent verification and equality with direct Eval.
- [The token check](tests/profile_eval.py) compared 18 merged builds per mapping using one key and a fixed 16-byte input for each mapping. All matched direct Eval. This is a regression check with a finite test vector.
- [The compatibility check](tests/profile_compatibility.py) generated one honest split and one honest merged exchange per build. Each producer accepted its own exchange. Each of the other 35 binaries rejected its request, full transcript and finalization, giving 72 successful exchanges and 7,560 expected rejections. Rejection can occur during framing, local state checks or proof verification.
- [The parameter checks](scripts/check_profiles.py) use exact integer comparisons. [The benchmark driver](scripts/bench.py) checks both proofs, token equality and serialized sizes. [The exporter](scripts/report.py) validates CPU affinity, build metadata, trial indices and byte totals.

### Measurement conditions

The measurements use the code at [33e00e7](https://github.com/LatticeProofs/Beasley/commit/33e00e7a79f1430224f4bd82f7799ad9d4bbe868). The 30 groups ran sequentially on one logical CPU (20) of an AMD EPYC 9634 with Rust 1.95.0 and `-C target-cpu=native`. Each group used three warmups and 30 measured trials. All 900 measured trials passed. Every trial uses fresh keys, coins and an independent 16-byte input. Split draws its input after preprocessing.

Cold starts a fresh process for each command. Times include startup, local file reads, checks, writes and durable replay markers. The operating system page cache stays enabled. Resident uses fresh workers per trial, includes first-call startup and retains state between calls. Both exclude transport delay and bandwidth.

Client time covers Request and Finalize, including verification of NIZK2. Server time covers verification of NIZK1, evaluation and creation of NIZK2. Full slot time adds offline work. First use also adds setup and key generation. Standalone public verification and direct Eval run as separate controls. Totals are calculated per trial before aggregation. The median averages observations 15 and 16. The p95 is observation 29 in ascending order.

[Summary and p95](benchmark/communication-summary.csv) · [900 measured samples](benchmark/communication-samples.csv) · [Source manifest and binary hashes](benchmark/communication-builds.csv)

The manifest hash covers the sorted JSON dictionary of source SHA-256 digests from `scripts/bench.py`, excluding the executable, which is listed separately. Published files contain only public profile names, counts, timings, memory measurements and hashes. Merkle randomness, compiler differences and host load can change results.

## Security review still required

Both roles use the masked proof path. Functional acceptance and the PCS inequalities do **not** prove joint zero knowledge, soundness, extraction or Fiat–Shamir security. The packed commitments require hiding and binding arguments for their revised dimensions and message scales. The input pad needs an adaptive-input argument. The paired sumcheck needs a joint simulator and an analysis of correlated terminal constraints and challenge timing. The two exchange orders require separate review. See [the underlying protocol limitations](PROTOCOL.md#security-and-limitations).

Use disposable keys and synthetic inputs. Keep every mask and opening private and use each slot only once. The server ledger is shared across split and merged exchanges for a given key, map and layout. Changing the map or layout changes the slot namespace. A failed operation can consume a slot. Tests do not establish crash recovery. Keep private state, including the file containing the input, under trusted local control and never restore a used slot. This research branch is unsuitable for deployment.
