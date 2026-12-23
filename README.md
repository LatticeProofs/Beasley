# Beasley

Beasley is a Rust research implementation of a lattice-based verifiable oblivious pseudorandom function (VOPRF). The client blinds a 16-byte input and obtains a 16-byte token. The client proves the SHAKE256 computation and the blinding equations. The server proves the response equations against its public key. Each party uses a single binary Longfellow opening with Quotient-free Ring Switching (QFRS).

**Research use only.** Both proofs use masking. The combined protocol still lacks a joint zero-knowledge proof, a full extraction argument and a Fiat–Shamir security analysis. Use synthetic inputs and disposable keys.

[Communication experiments and acceptance](ACCEPTANCE.md) · [Default protocol](PROTOCOL.md) · [Code guide](DEVELOPMENT.md) · [Earlier baseline](BENCHMARK.md)

## NIZK optimization experiments

[Binding rows, PCS profiles, benchmarks and reproduction](NIZK-OPTIMIZE.md) compare four single-input HashPRG builds. On one CPU the smallest merged proof pair measured 72,960 B at the median. With a validated key the fastest median exchange was 73.11 ms using binding rows alone. The two experimental switches are opt-in. See the [fresh-key and repeated-key data](benchmark/nizk-optimize).

## HashPRG experiment

[Single-core benchmark and protocol notes](HASHPRG.md) · [360 samples](benchmark/hash-prg-samples.csv) · [Medians, means and p95](benchmark/hash-prg-summary.csv)

With `--joint-mask --tuned --aligned` in split mode, the client proof took **20.865 ms to prove and 10.170 ms to verify** and occupied **47,952 bytes** at the median. The matching SHAKE96 measurements on the original commit were 76.364 ms, 23.842 ms and 61,616 bytes. These figures exclude witness preparation and the request payload. The custom MLWE map is experimental. Its 128-bit quantum security target remains unverified.

```bash
bash run.sh --hash-prg --joint-mask --tuned --aligned demo
bash run.sh --hash-prg --joint-mask --tuned --aligned demo --merged
bash run.sh --hash-prg --joint-mask --tuned --aligned test
```

## Try the smaller proofs

The `communication-optimizations` branch keeps the original defaults. To run all five optimizations, choose one of the following examples. The [acceptance report](ACCEPTANCE.md) explains the new payloads, 50-query PCS parameters, paired sumcheck, single-core timings and proof sizes for both mappings. These experiments still require security review.

```bash
bash run.sh --joint-mask --tuned --aligned demo              # SHAKE96, split
bash run.sh --mds --joint-mask --tuned --aligned demo        # MDS, split
bash run.sh --mds --joint-mask --tuned --aligned demo --merged
```

Cold split medians in bytes for all five optimizations, including both proofs. The full slot includes 65,536 B of preprocessing.

| Map | PCS | Other proof | Proof pair | Online incl. payload | Full slot |
|---|---:|---:|---:|---:|---:|
| MDS | 64,928 | 28,032 | 92,960 | 117,584 | 183,120 |
| SHAKE96 | 68,176 | 28,256 | 96,432 | 121,056 | 186,592 |

Use the same build for both roles and verification. For the payload changes alone, use `--joint-mask` without `--tuned --aligned`. The protocol description, file lengths and unflagged commands below refer to the baseline unless stated otherwise.

## Run a complete exchange

Run these commands at the repository root on Linux x86-64. The tested environment has Rust 1.95 (including Cargo), Git, Bash, GNU coreutils, Python 3.10+, a C compiler and OpenSSL development files with libcrypto. A clean build needs access to GitHub and crates.io.

```bash
bash run.sh demo
bash run.sh --mds demo --merged
```

The launcher builds a release binary and runs both parties in private temporary directories on one machine. A successful demo prints `PASS: independent public verification and Finalize == Eval`. It removes the example keys and messages on exit. [Run the roles separately](PROTOCOL.md#split-mode) to inspect the packets.

### Choose a mapping and schedule

| Command | Message map | Exchanges |
|---|---|---|
| `bash run.sh demo` | SHAKE96 | One offline and one online |
| `bash run.sh demo --merged` | SHAKE96 | One online |
| `bash run.sh --mds demo` | SHAKE256 + Cauchy MDS | One offline and one online |
| `bash run.sh --mds demo --merged` | SHAKE256 + Cauchy MDS | One online |
| `bash run.sh --hash-prg demo` | SHAKE256 + CBD2 + public ring matrix | One offline and one online |
| `bash run.sh --hash-prg demo --merged` | SHAKE256 + CBD2 + public ring matrix | One online |

Use **split** when the parties can prepare single-use slots before the input arrives. Use **merged** to run on demand without offline files. The schedules share a replay ledger per key and mapping, and use distinct transcript domains.

Select `--mds` or `--hash-prg` **before** the command to change the message map. Changing maps generally changes tokens for the same key and input. Always use the same mapping on the client, server and verifier. The default remains SHAKE96. Put `--merged` **after** the command to change only the schedule.

## Build and test

```bash
bash run.sh build
bash run.sh test
bash run.sh --mds test
```

The launcher fetches [Longfellow v2 at fde2947a](https://github.com/longfellow-zk/longfellow-zk/tree/fde2947ad7d3b9a7ea603711da63739faf26ae21) into `upstream/`, applies [the checked-in patch](longfellow.patch) and checks its contents on each build. Start with the launcher so the patched library exists when Cargo reads the manifest. Each mapping has its own target directory. Rebuild on each machine because the default flags select native instructions.

```bash
build/target-shake96/release/beasley-qfrs --help
build/target-mds/release/beasley-qfrs --help  # after building with --mds
```

Each test command covers both schedules. It exercises the arithmetic and message map, public verification, malformed and corrupted packets, cross-schedule rejection, slot reuse, concurrent replay and independent reblinding.

## Reproduce the single-core measurements

Choose an allowed logical CPU with `taskset -pc $$`. Replace 20 below if needed. Run each group sequentially and use a new output directory. The controller and every Rust process verify a single-CPU affinity mask.

```bash
cpu=20
for map in shake96 mds; do
    mapping=()
    if [[ $map == mds ]]; then mapping=(--mds); fi
    for process in cold resident; do
        mode=()
        if [[ $process == cold ]]; then mode=(--cold); fi
        for schedule in split merged; do
            flow=()
            if [[ $schedule == merged ]]; then flow=(--merged); fi
            bash run.sh "${mapping[@]}" bench "${mode[@]}" "${flow[@]}" \
                --cpu "$cpu" --warmup 3 --samples 30 \
                --out "runs/$schedule-$map-$process"
        done
    done
done
```

Cold measurements start a process for each command and include local file loads, checks and writes. Resident measurements start a fresh worker for each party in each trial. Both exclude network delay. The [benchmark report](BENCHMARK.md) separates online cost, full-slot cost and first use, with packet sizes for PCS, other proof messages and payload.

A completed run contains `PASS`, `samples.csv`, `summary.csv` and `environment.json`. The last file records source and executable hashes. Generated files stay under `runs/` and `build/`. The [published data](benchmark/) contain no inputs, keys, proofs or machine login names.

## Where to start reading

1. Follow [the demo](scripts/demo.sh) and [the CLI dispatcher](src/main.rs) to see which party creates each file.
2. Read [the split protocol](src/voprf.rs) and [the merged protocol](src/merged.rs). Both call the [same proof frontend](src/mod.rs).
3. Use [the code guide](DEVELOPMENT.md) for layout invariants, optimization details, tests and change checklists.

The current implementation runs from the root. Previous versions remain available through Git history. Existing scripts can keep the executable name `beasley-qfrs`.
