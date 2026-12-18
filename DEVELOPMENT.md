# Reading and changing Beasley

This page covers the original profiles. See [the branch acceptance report](ACCEPTANCE.md) for the new experiments, commands and results.

[Quick start](README.md) · [Protocol](PROTOCOL.md) · [Benchmark report](BENCHMARK.md)

## Follow one request

Start in [scripts/demo.sh](scripts/demo.sh). It drives the same file commands as the benchmark. [src/main.rs](src/main.rs) bounds file reads, creates outputs exclusively, dispatches each role and emits named timing fields. The file commands and worker mode call the same protocol functions.

| Step | Code to read | Invariant |
|---|---|---|
| Prepare a split slot | [voprf.rs](src/voprf.rs) · `pre_client`, `pre_server` | Only send the input-independent commitment fragment. Never reuse the hidden 128 masks. |
| Assemble a request | [voprf.rs](src/voprf.rs) or [merged.rs](src/merged.rs) · `request` | Both statements bind the entire commitment, including the fragment sent offline. |
| Prove the client relation | [mod.rs](src/mod.rs) · `prepare`, `prove_core` | Check the packed Keccak trace against an independent SHAKE256 squeeze. Commit before drawing projection challenges. |
| Evaluate | [server.rs](src/server.rs) and the selected `blind_eval` | Verify the client proof before consuming the slot. The two schedules share replay identifiers and use different proof domains. |
| Verify and unblind | `finalize` in the selected schedule | Check local state and the server proof against this request before unblinding. |
| Check independently | [main.rs](src/main.rs) · `verify`, `merged-verify`, `eval` | The public verifier needs no secrets. Direct Eval needs the clear input and secret key and runs only as a separate experimental control. |

A split server authenticates a pending record containing its precomputed values. A merged server validates the key and generates the errors during the single exchange. Preserve the order of checks and durable writes when modifying either path.

## The proof in four steps

1. [layout.rs](src/layout.rs) gives each role its committed bit count, active projection bits, pad count and frontend message count. The client projects only the rate prefixes from the complete Keccak states. `Role::address` skips unused state bits. The server uses a contiguous witness. Carry width and tree depth are different for the server.
2. [lattice.rs](src/lattice.rs) and [server.rs](src/server.rs) compute the two public projections. [projection.rs](src/projection.rs) batches rows and incorporates negacyclic reduction in the transposed weights. The honest ring product uses a twisted NTT. The proof uses no private quotient polynomial.
3. [gkr.rs](src/gkr.rs) runs the same challenge schedule for a prover with a witness and a verifier consuming incoming words. The client reduces the sponge and two product trees. The server reduces the trees only. Carry bits, sumcheck messages and terminal values use fresh masks. The two sponge boundary equations are batched into the final input claim.
4. [packing.rs](src/packing.rs) reduces the binary claim inside the existing commitment session. [wire.rs](src/wire.rs) serializes the canonical proof and then removes recoverable values. Validation ends only after the reconstructed rows, Merkle opening and canonical seal have all been checked.

### Where the work is saved

| Area | Mechanism | Source |
|---|---|---|
| Message map | The optional Cauchy map needs 151 permutations instead of 226. Its transposed weights enter the same projection. It changes the token function. | [keccak.rs](src/keccak.rs), [lattice.rs](src/lattice.rs) |
| First Keccak folds | Keep 25 packed lanes per block for two challenges, then expand groups of four with public basis weights. | [first.rs](src/first.rs) |
| Remaining folds | Reuse endpoints, recompute the quadratic leading coefficient and absorb wire weights into F, D and G. | [dense.rs](src/dense.rs), [gkr.rs](src/gkr.rs) |
| Field operations | Public projection uses AVX-512 IFMA when available. Four binary-field lanes share carry-less multiply and delayed reduction. | [projection.rs](src/projection.rs), [simd.rs](src/simd.rs) |
| Product trees | Detect public doubling runs, use a fixed-base exponent table and restore omitted unit leaves algebraically. | [tree.rs](src/tree.rs), [simd.rs](src/simd.rs) |
| Packing | Pack 128 bits per word and factor the common trace-dual denominator out of each tile. | [packkern.rs](src/packkern.rs), [packing.rs](src/packing.rs) |
| Public inputs | Expand public matrices through OpenSSL with a Rust fallback, cache by seed and dimensions, and load only needed segments from trusted local files. | [public_xof.rs](src/public_xof.rs), [local_params.rs](src/local_params.rs) |
| Opening | Restore 84 fixed evaluations and two rows at each of 84 queries. The saving is 4,032 bytes per proof. | [wire.rs](src/wire.rs), [longfellow.patch](longfellow.patch) |

### Keep these boundaries intact

- The root [Cargo manifest](Cargo.toml) builds the pinned Longfellow library. The patch mounts the frontend inside its v2 module to share private packing and transcript interfaces. Review patch changes against the pinned revision. The launcher checks the exact diff. A clean checkout fetches its own dependency.
- `BQFRS001` is the sealed canonical representation. `BQFRS002` is the transport. Never accept a reconstructed polynomial or a parsed field as an authenticated proof on its own.
- Coordinate changes to the geometry, message order or layout across [mod.rs](src/mod.rs), [layout.rs](src/layout.rs), [wire.rs](src/wire.rs), [the test decoder](tests/common.py) and [the measurement decoder](scripts/bench.py). The latter two are independent checks. Revisit transcript versioning, proof security and migration before changing a domain.
- Native dispatch checks public CPU features and group dimensions. Retain the scalar fallback and differential tests. Never use witness values to select public exponent table addresses. The sampler is variable-time.
- The public cache is expendable. A stale or malformed segment causes local re-expansion. File length errors fail. The private ledger is authoritative and must remain durable for the lifetime of the key.

## Verify a change

```bash
rustfmt --edition 2021 --config skip_children=true --check src/*.rs tests/components.rs
bash run.sh test
bash run.sh --mds test
```

[Component tests](tests/components.rs) use production arithmetic and include independent wire counts, sponge addressing and a cache invalidation check. [The protocol harness](tests/protocol.sh) runs the [split](tests/split.py) and [merged](tests/merged.py) suites in isolated temporary directories. They assert rejection, absence of unauthorized output files, replay behavior and agreement with direct evaluation.

To check cost, follow [the reproduction commands](README.md#reproduce-the-single-core-measurements). The benchmark starts its timer before dispatch. A cold call ends at process exit. A resident call ends on the worker's DONE record. The local worker pipe carries tab-separated filenames and assumes a trusted controller. The benchmark recomputes packet totals from serialized bytes and checks source hashes before and after each run. Never commit a working ledger, key, input or transcript.
