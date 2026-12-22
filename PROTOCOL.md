# Protocol and file formats

This page describes the default parameters and layouts. For the experimental payloads, paired sumcheck and 50-query PCS, see [Communication experiments](ACCEPTANCE.md#what-changed).

[Quick start](README.md) · [Code guide](DEVELOPMENT.md) · [Packet costs](BENCHMARK.md)

This is a local demonstration of the protocol. Each file in a command denotes raw bytes. The only public inputs the parties need before a run are the authenticated setup and public key. Keep the private files under separate access control in any multi-user experiment.

## Message maps

The default build uses SHAKE96. Pass `--mds` before the launcher command for the Cauchy MDS mapping. Its binary is `build/target-mds/release/beasley-qfrs`. Use `--hash-prg` for the [experimental CBD2 mapping](HASHPRG.md#mapping-and-proof). All three builds squeeze standard SHAKE256 on the raw 16-byte input. They map the resulting bytes to ring coefficients differently. **The same key and input generally give different VOPRF tokens across mappings.** Use the same mapping for both roles and public verification. Choose a separate key, ledger and application namespace for a new deployment. A migration needs new tokens and test vectors. The slot identifier, local bindings and Fiat–Shamir domain separate the profiles.

| Client parameter with default flags | SHAKE96 | SHAKE + MDS | HashPRG |
|---|---:|---:|---:|
| Squeezed bytes | 30,720 | 20,536 | 2,560 |
| Keccak-f permutations | 226 | 151 | 19 |
| Active projected bits | 298,112 | 216,640 | 72,832 |
| Product-tree depth and carry width | 19 | 18 | 17 |
| Client rows transmitted | 20 | 16 | 9 |

## Split mode

Build with `bash run.sh build` from the repository root before starting this example. The example uses SHAKE96. Substitute `target-mds` for `target-shake96` after building the MDS mapping.

The setup and public key must be authenticated independently. This file-based example illustrates ownership. Each command that creates a file requires a fresh destination. Keep private state and writable directories exclusively under the control of their owner.

```bash
umask 077
bin="$PWD/build/target-shake96/release/beasley-qfrs"
mkdir -m 700 private
cd private
"$bin" setup setup
"$bin" keygen setup server
pk=server/public.bin

# Offline. Each slot supports one request for a future input.
"$bin" --public-file client.public pre-client setup "$pk" client preq
"$bin" --public-file server.public pre-server setup server preq prep

# Online. Only request and response cross the network here.
head -c 16 /dev/urandom >input
"$bin" --public-file client.public request setup "$pk" client prep input state request
"$bin" --public-file server.public blind-eval setup server request response
"$bin" --public-file client.public finalize setup "$pk" state request response output

# Optional public transcript check and local correctness experiment.
"$bin" verify setup "$pk" preq prep request response
"$bin" eval setup server input expected
cmp output expected
```

Only the public setup, public key and four named packets may be shared. Direct Eval consumes the unblinded input and is for a local control experiment. **Never transmit input, state, private server files, the ledger or client slot directories.** The demo uses no network transport. A service must provide authenticated setup, key distribution, storage isolation and session routing.

| Phase | Direction | File | Contents |
|---|---|---|---|
| Offline | Client to server | preq | 25 ring elements for c_r and the 23,552 input-independent bytes of d_x |
| Offline | Server to client | prep | 10 ring elements for v |
| Online | Client to server | request | 32-byte j, 5 ring elements for C_x, 128 coefficients of d_x, NIZK1 |
| Online | Server to client | response | 1 ring element for u, NIZK2 |

Both phases use one request and one response. To prepare more slots, repeat the two preprocessing commands with fresh client directories and filenames while retaining the same server directory. The server uses a single directory per public key and slot. The index is SHA-256 of the versioned slot prefix, pk and c_r. Reconstructing and checking j binds it to the public statement. Durable create-new markers serialize attempts. The server records c_r before preprocessing, verifies NIZK1 before spending the slot and marks the slot used before releasing a response. The client spends the slot before proving. After an interrupted operation a slot may be lost. Do not roll back, duplicate, prune or separately replicate the ledger under a live key. Local storage must be trusted. Checksums alone cannot prevent deliberate changes.

The client samples a fresh ρ_x in each offline slot. It computes the commitment to zero and sends the five leading ring elements and the final 384 coefficients of the sixth. Only the first 128 coefficients of that sixth element change when the input is added. **Keep these 128 masks and all openings private and use them once.** The proof statement contains the entire reconstructed commitment. The server binds the offline fragment in the local slot tag and keeps the replay key independent of that fragment. A second reservation for the same c_r fails even if the fragment changes.

## One-round mode

Pass `--merged` after `demo` or `bench`. For a standalone exchange, use the following commands with the setup, binary and key from the earlier example. Run inside the private directory. This example needs new output filenames and keeps the same persistent server ledger.

```bash
head -c 16 /dev/urandom >input.m
"$bin" merged-request setup "$pk" input.m state.m request.m
"$bin" merged-blind-eval setup server request.m response.m
"$bin" merged-finalize setup "$pk" state.m request.m response.m output.m
"$bin" merged-verify setup "$pk" request.m response.m
"$bin" eval setup server input.m expected.m
cmp output.m expected.m
```

The request contains C_x, c_r, the entire d_x and NIZK1. The reply contains v, u and NIZK2. The server checks NIZK1, derives the slot identifier locally and durably marks it used. It validates the key pair and samples both fresh errors before generating NIZK2. There is no separate preprocessing exchange, precomputed file or pending slot. The client retains a 1,328-byte local state and verifies NIZK2 before finalizing. The split and merged transcript domains are distinct. Both modes share replay markers for a given mapping. Lost replies require a fresh request.

## Cold processes and offline files

In the split cold benchmark, each party writes a separate 4,776,064-byte file of expanded public matrices for this slot using `--public-file`. Keep both files local. The format uses native byte order. The option is also accepted on the three online commands. Request and Finalize load selected segments from the client's file. BlindEval loads all segments from the server's file. Each segment has a BLAKE3 checksum over the byte order, domain, matrix seed and data. The reader checks canonical coefficients and recomputes a segment on checksum or coefficient failure. Opening a file of the wrong length fails. Never use a file supplied by a peer. Omit the flag throughout for on-demand expansion.

Both split benchmarks validate the key pair and sample both errors during offline server processing. The private pending file stores their packed digits and a domain-separated HMAC-SHA256 tag binding the record to the validated key pair. BlindEval checks this tag before using the record. Consume or retire outstanding slots before a wire-format change. Keep the ledger for every live key. The compact proof tag is `BQFRS002`. Both peers must agree on the mapping and schedule.

## Packet and state reference

| Item | Bytes before any proof | Owner or direction |
|---|---:|---|
| Setup, included in public key | 96 | Public |
| Public key | 61,568 | Server to client, once |
| Secret key | 3,216 | Server only |
| Split preprocessing request | 125,952 | Client to server |
| Split preprocessing reply | 40,960 | Server to client |
| Split request | 21,536 | Client to server, followed by proof 1 |
| Split reply | 4,096 | Server to client, followed by proof 2 |
| Merged request | 147,456 | Client to server, followed by proof 1 |
| Merged reply | 45,056 | Server to client, followed by proof 2 |
| Client pending / server pending | 154,016 / 172,768 | Local, split only |
| Client state, split / merged | 168,240 / 1,328 | Client only |

The client keeps its input, private state and resulting token local. Retain request and response files for public verification. For a split transcript retain the two offline packets as well. Never restore a used slot from backup. If a message is lost, start with fresh randomness. The demo validates correctness by running direct Eval in a controlled local experiment.

## Relation and implementation details

* The single-tag profile follows [LeOPaRd, Figures 8 and 9](https://opencryptology.org/2024/1615.pdf#page=27). It has a 16-byte input and output, a 16-byte server noise seed, its 32-byte public digest, and independent setup seeds ordered ck1, ck3, ck2. The group of 96 setup bytes is embedded in the 61,568-byte public key. The secret key has 3,216 bytes.
* Arithmetic uses the Goldilocks prime q = 2^64 − 2^32 + 1, the ring modulo X^512 + 1 and extension u² = 7. Each ring polynomial uses 4,096 bytes of canonical little-endian coefficients. Seeded public matrices use rejection sampling. Ternary secrets are sampled uniformly before positive and negative bit decomposition. Both signed-zero encodings are allowed by the relation.
* In split mode the client precomputes c_r, the input-independent part of d_x and R A_r. The server computes v = A_r k + e_s and retains the private opening until it consumes this slot. Online the client forms C_x = R A_r + H(x) and commits to x. The server forms u = C_x k + e'_s. Finalize verifies NIZK2 before rounding u − R v with public dither and hashing the result. Direct Eval uses independent input-dependent deterministic noise before rounding. Both paths bind the public key. See `src/server.rs` for the exact domain-separated XOF inputs and the finite-precision sampler.
* SHAKE96 reduces 2,560 little-endian 96-bit integers modulo q. MDS reduces 2,567 little-endian 64-bit words to z and computes [I | C]z. With zero-based indices, C[i,j] = 1/(i − (2560 + j)) over the prime field for 0 ≤ i < 2560 and 0 ≤ j < 7. The transposed projection multiplies by [I | C]ᵀ. HashPRG decodes 5,120 four-bit CBD2 coefficients and projects the linear ring map `A s + e` onto the same SHAKE bits. The proof covers all 24 rounds per permutation, sponge feedback, capacity, padding and the final block. The binary commitment contains x and full output states along with the sign bits and carry pads.
* QFRS applies the [Grand Danois rotation projection](https://opencryptology.org/2026/1196.pdf#page=7) and [Akita residue recurrence](https://opencryptology.org/2026/1983.pdf#page=135). After commitment and masked fingerprints, two extension-field challenges batch rows and evaluate the reduced residual. The public transposed weights fold the ring modulus into 36 client equations or 26 server equations with no secret ring quotient. The NTT is used to construct honest ring products.
* Each role has one binary Polygero participant. Two exponent-product trees check the two coordinates of a single extension-field projection. A precommitted one-time pad hides each small integer carry. Masked sumchecks with two transmitted coefficients per round, terminal masks and the packing equations use the same session. The verifier recomputes the public weights, authenticates both packing equations, every terminal constraint, both fingerprints and the shared column opening, then checks the final transcript seal.

## Proof format and verification

Each round sends two independently masked field elements. In the tree and the Keccak block variables (eight for SHAKE96 and MDS, six or five for HashPRG), the public affine factor is known to the verifier. The remaining polynomial has degree at most two. The full product still has degree at most three. For the eleven wire variables the prover uses F = W(A+C), D = WB and G = C on the Boolean cube, then folds their multilinear extensions to check F + DG. The verifier propagates the corresponding transposed weights. Terminal cross terms, product masks and carry pads stay in the proof system. Both parties use a single joint opening per proof.

The `BQFRS002` transport preserves the canonical internal proof sealed under `BQFRS001`. It encodes Z in a basis omitting the 84 fixed zeros. Each of the 84 opened columns also omits two recoverable rows. The verifier restores Z before deriving the query points, reconstructs u and f* from the arithmetic and primary responses, authenticates every reconstructed column against the Merkle root and checks the seal over the reconstructed body. Each proof saves 4,032 bytes from the codec alone. This encoding adds no private inputs to the transmission. See [wire.rs](src/wire.rs) and [the runtime patch](longfellow.patch).

## Security and limitations

This is research code. It implements masked proofs on both sides and includes no opening stub or plaintext witness fallback. It has no independent proof of joint zero knowledge, knowledge extraction or Fiat–Shamir security for this custom composition. The public codec is a deterministic transformation of the canonical proof. Its privacy argument is conditional on the original proof being simulatable. The new frontend also requires an analysis of correlated terminal masks and adaptive message scheduling. In split mode the server sees the input-independent fragment before choosing v. In merged mode it sees the entire request before choosing v. Upstream proofs about a different frontend do not certify these compositions. The signed encodings enforce bounds on the noise. A malicious prover could still choose the noise within those bounds. NIZK2 concerns the online equations and the committed key. It does not prove a particular hidden seed was used to sample an online error.

The concrete SHAKE circuit and public seed expansion need separate justification in a programmable-oracle reduction. The 96-bit mapping is close to uniform in an ideal XOF model, with a vector distance bound of about 2^-84.68. For MDS the corresponding ideal-stream bound is at most binom(2567,8) × 2^-256. Any 2560 columns are invertible, so the bad event requires at least eight words at or above q. These estimates concern the two original mappings only. HashPRG has a separate security requirement for the structured output and its composition with public SHAKE queries. Rounding has nonzero failure probability. No 128-bit end-to-end claim is made. Sampling is variable-time, buffers are not guaranteed to be erased and the filesystem ledger assumes trusted local storage. Do not deploy with real secrets.
