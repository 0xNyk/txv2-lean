# txv2-lean

Lean 4 model of the Solana transaction v1 ([SIMD-0385](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0385-transaction-v1.md)) and v2 ([SIMD-0759](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0759-typed-transaction-signers.md), merged in PR #759) wire format. The Lean kernel checks a decode-after-encode round trip for every well-formed v1/v2 transaction, the SIMD-0791 size bounds for ML-DSA-44 signers, and the SIMD-0792 entry-leaf byte accounting. A deterministic generator emits 55 conformance vectors, and `txv2-diff` replays the 39 transaction vectors through four implementations:

| Implementation | Version |
| --- | --- |
| Lean model | Lean 4.36.0 |
| Agave | agave-transaction-view 10.1.0 @ `c166a83a` |
| Firedancer | `fd_txn_parse` from PR #13202, head `d6512209` (draft, unmerged) |
| `@solana/kit` | `8.7.0-experimental-20261222145545` |
| `@solana/web3.js` | `4.0.0-experimental-20261223183733` |

## Verification receipt

| Check | Result |
| --- | --- |
| Toolchain | Lean 4.36.0, pinned in `lean-toolchain`. No Mathlib, no dependencies |
| `lake build` | succeeds, 0 warnings |
| Theorems | 82: 35 in `Format.lean`, 30 in `Simd0791.lean`, 17 in `Simd0792.lean` |
| `sorry` | 0 |
| `#print axioms` (`Audit.lean`, covers all 82) | 32 depend on no axioms; 9 on `propext`; 20 on `propext`, `Quot.sound`; 21 on `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx`, no custom axioms |
| Conformance vectors | 55 in `vectors/conformance.json`, all match their expected outcome; reruns are byte-identical |

Reproduce:

```bash
lake build                 # 0 warnings
lake exe txv2-vectors      # writes vectors/conformance.json; fails if any vector misses its expected outcome
lake env lean Audit.lean   # #print axioms for all 82 theorems
```

| Area | What is proved | Key theorems |
| --- | --- | --- |
| Wire format | For every well-formed v1 or v2 transaction, `decodeTransaction (encodeTransaction tx) = ok tx` | `decode_encode_transaction` |
| compact-u16 | Decoding the canonical compact-u16 encoding of any u16 recovers the value (legacy/v0 length prefix only) | `compact_roundtrip` |
| SIMD-0791 | No v2 transaction with 4+ ML-DSA-44 signers fits in 12,288 bytes; none with 3+ fits in 8,192 bytes | `no_v2_with_four_or_more_mldsa44_fits_12288`, `no_v2_with_three_or_more_mldsa44_fits_8192` |
| SIMD-0791 | A v2 transaction with two ML-DSA-44 signers fits in 8,192 bytes iff its message is at most 724 bytes, and in 12,288 bytes iff its message is at most 4,820 bytes | `v2_all_mldsa_size_eq`, `two_mldsa44_fits_8192_iff`, `two_mldsa44_fits_12288_iff` |
| SIMD-0791 | Every row of the SIMD-0791 conformance table, for v1 and v2, SIMD-0791 inactive and active | `conformance_8192`, `conformance_8193`, `conformance_12288`, `conformance_12289`, `conformance_legacy_v0` |
| SIMD-0792 | Exactly one entry leaf per transaction, and every leaf preimage is 33 bytes | `one_leaf_per_transaction`, `new_leaf_bytes_constant` |

Full theorem list: [Theorems](#theorems). Scope: wire format, structural sanitization and byte accounting. Signature verification, signer address derivation, and the blake3/sha256 hashes are not modeled. See [Scope and limits](#scope-and-limits).

Mainnet measurements behind the SIMD-0791 and SIMD-0792 work: [solpq.xyz](https://solpq.xyz).

## Differential results

Full matrix and per-vector log: [DIFF_REPORT.md](DIFF_REPORT.md), `crosscheck/diff.log`. Counts are over the 39 transaction vectors.

| Comparison | Agree | Differ |
| --- | ---: | ---: |
| Agave sanitized vs Lean parse + sanitize | 36 | 3 |
| Kit `getTransactionDecoder` vs Lean parse + sanitize | 30 | 9 |
| web3.js vs Lean verdict, SIMD-0791 active | 33 | 6 |
| web3.js vs Lean verdict, SIMD-0791 inactive | 31 | 8 |
| Firedancer #13202 vs Lean verdict, SIMD-0791 inactive | 39 | 0 |

Wherever an implementation accepted a vector and Lean parsed it, version, signature count and message length matched Lean.

### `@solana/kit` v1 framing bugs

Kit's `getTransactionDecoder` accepts malformed v1 bytes that Lean, Agave, web3.js and Firedancer reject:

- `hdr-v1-truncated-signature`: a v1 missing its last signature byte. The v1 path takes the message as everything except the last 64 x signature-count bytes, so the missing byte shortens the message instead of failing.
- `hdr-v1-trailing-byte`: one byte after the signature is absorbed into `messageBytes`.
- `hdr-v1-config-mask-bit0-only`: priority-fee bit 0 set without bit 1, which SIMD-0385 declares invalid.
- Supplemental probe: the live v2 transaction with its version byte changed from 0x82 to 0x81 is accepted as v1, with a 4,062-byte message of which only 392 bytes are the message.

In each of these cases the compiled-message decoder does not consume the message bytes it is given, yet `getTransactionDecoder` returns success. Kit rejects the same malformations in v2.

### Firedancer #13202

- PR #13202 parses the v2 wire format, including typed signatures. Only its ML-DSA-44 verification is a stub.
- `FD_TXN_MTU` is 8,192 in the PR head, so every vector above 8,192 bytes is rejected, including those SIMD-0791 accepts once active. It matches the SIMD-0791 inactive results on all 39 vectors.
- It rejects `hdr-v1-config-mask-0x1f` and `hdr-v2-config-mask-0x1c` because heap-size bit 4 is set with value 0. The Lean sanitizer now applies the same SIMD-0385 heap-size rule. agave-transaction-view, Kit and web3.js accept these two vectors; Agave checks heap size later, in runtime transaction limits.

### Other differences

- Agave transaction-view does not enforce the 12-signature cap or the heap-size value check; both are runtime checks. These are the 3 Agave differences.
- Kit decodes without sanitizing, so it also accepts fee-payer-readonly, zero required signatures, too few addresses and 13 signers.
- web3.js v1 `VersionedTransaction.deserialize` enforces no byte-size limit and skips some v1 sanitization rules. v2 `TransactionV2.from` enforces its size limit (8,192 by default, 12,288 selectable) and checks ML-DSA-44 typed-signer address derivation. The synthetic ML-DSA-44 vectors now carry real public keys, canonical bumps and derived signer addresses, so web3.js accepts the well-formed ones.

## Quickstart

Lean (toolchain pinned in `lean-toolchain`):

```bash
lake build                 # 0 warnings
lake exe txv2-vectors      # writes vectors/conformance.json; fails if any vector misses its expected outcome
lake env lean Audit.lean   # #print axioms for all 82 theorems
```

Differential run (needs git, a C compiler, Rust >= 1.98.1 and Node >= 22):

```bash
crosscheck/fetch-deps.sh   # fetches pinned Agave, SDK and Firedancer PR #13202 sources; builds both harnesses
cd crosscheck
npm install                # pinned preview @solana/web3.js and bundled @solana/kit
./target/debug/txv2-crosscheck ../vectors/conformance.json
node txv2-diff.mjs         # writes diff.log and diff-results.json
```

`fetch-deps.sh` checks out each dependency by commit into gitignored `.deps/` folders. `CARGO` and `CC` select the toolchain. `TXV2_SDK_ROOT` can point the runner at another `node_modules/@solana`.

## Sources

| Source | Pin | Used for |
| --- | --- | --- |
| SIMD-0385 Transaction V1 Format | solana-improvement-documents | v1 layout, version byte 129, header rules, config mask, heap size, constraints (12 signatures, 64 instructions) |
| SIMD-0759 Typed Transaction Signers | solana-improvement-documents PR #759, merged; head `cf1532e6`, merge commit `74c50984`. | v2 version byte 130, typed signature layout, scheme table (Ed25519 0/0/64, ML-DSA-44 1/1312/2420), entry hashing rule |
| SIMD-0791 | PR #791, commit `000fcbea` | shared v1/v2 limit 8,192 -> 12,288, legacy/v0 stays 1,232, conformance rows, 8,554 / 8,555-byte message cases |
| SIMD-0792 | PR #792, commit `80451e89` | one leaf per transaction, `sha256(0x00 \|\| message_hash)`, message hash = `blake3("solana-tx-message-v1" \|\| message)` |
| agave-transaction-view | 10.1.0 @ `c166a83a` | little-endian byte order, config mask checks, cross-check decoder |
| typed-signature, short-vec | blueshift-gg/solana-sdk @ `68650ae7` | typed signature lengths 65 and 3,734; compact-u16 rules |
| Firedancer | PR #13202 @ `d6512209` | differential parser |
| Live Edgenet v2 transaction, slot 2118255 | `vectors/edgenet_slot2118255.hex` | real-transaction fixture and ML-DSA-44 signer key |

## Files

- `TxV2Lean/Format.lean`: wire types, serializer/deserializer, compact-u16, structural sanitization including the heap-size check, round-trip proofs
- `TxV2Lean/Simd0791.lean`: size limits and ML-DSA-44 signer-count bounds
- `TxV2Lean/Simd0792.lean`: entry-leaf separation and per-transaction leaf byte delta
- `TxV2Lean/Vectors.lean`, `Main.lean`: vector generator behind `lake exe txv2-vectors`
- `Audit.lean`: `#print axioms` for every theorem
- `vectors/conformance.json`: generated vectors
- `vectors/edgenet_slot2118255.hex`: live v2 fixture
- `crosscheck/`: Agave cross-check, Firedancer harness, `txv2-diff.mjs`, `fetch-deps.sh`
- `DIFF_REPORT.md`: differential matrix and findings
- `verify.log`: build, generator, axiom audit and cross-check output

## Wire format modelled

v1 (SIMD-0385) and v2 (SIMD-0759) share one message layout:

```
VersionByte u8 (129 = v1, 130 = v2)
num_required_signatures u8 | num_readonly_signed u8 | num_readonly_unsigned u8
TransactionConfigMask u32 LE
LifetimeSpecifier [32]
NumInstructions u8 | NumAddresses u8
Addresses [32] * NumAddresses
ConfigValues [4] * popcount(mask)
InstructionHeaders (program index u8, account count u8, data len u16 LE) * NumInstructions
InstructionPayloads (account indices, data) per instruction
then v1: Signatures, 64 B each
     v2: TypedSignatures, each scheme(1) || bump || public_key || signature
```

Typed signature sizes: Ed25519 `1 + 64 = 65`; ML-DSA-44 `1 + 1 + 1,312 + 2,420 = 3,734`.

**compact-u16 is not part of v1/v2.** SIMD-0385 uses fixed-width u8/u16 counts. compact-u16 (short_vec) is the legacy/v0 length prefix. It is modelled anyway, with a round-trip theorem, because a first byte with the high bit clear means legacy/v0.

## Theorems

All 82 theorems are listed with their `#print axioms` output in `verify.log`. None uses `sorryAx` or a custom axiom. 32 depend on no axioms; the rest use only Lean's standard `propext`, `Quot.sound`, and in some cases `Classical.choice`.

### Format.lean
- `readBytes_append`, `readBytes_length`, `readBytes_split`: fixed-length reads.
- `leVal_encU16LE`, `leVal_encU32LE`, `readU16LE_enc`, `readU32LE_enc`: little-endian round trips.
- `compact_roundtrip` (plus `_short`, `_mid`, `_long`): decoding the canonical compact-u16 encoding of any u16 recovers the value and consumes exactly the encoded bytes. `encodeCompact_length_le`: at most 3 bytes.
- `ed25519_typed_len = 65`, `mldsa44_typed_len = 3734`.
- `decodeTypedSig_encode`, `encodeTypedSig_length`, `decodeV1Sig_encode`, `decodeN_encode`, `decodeInstrHeader_encode`.
- `decodeMessage_encode`: message decode after encode returns the message and stops where the signatures start.
- `scanTyped_encode`, `decodeN_v1_encode`: signature sections.
- `decode_encode_transaction`: for every well-formed v1 or v2 transaction, `decodeTransaction (encodeTransaction tx) = ok tx`.

### Simd0791.lean
- `shared_limit`: v1 and v2 share one limit in both feature states. `legacy_v0_unchanged`: 1,232. `limit_increase_is_fifty_percent`.
- `conformance_8192`, `conformance_8193`, `conformance_12288`, `conformance_12289`, `conformance_legacy_v0`: every row of the SIMD-0791 conformance table, for v1 and v2 and both feature states.
- `mldsa44_typed_signature_bytes`: 3,734 = 2,420 + 1,312 + 1 + 1.
- `typed_signatures_length`, `all_mldsa_length`: serialized typed-signature bytes.
- `message_length_lower_bound`: message >= 42 + 32 * NumAddresses.
- `v2_all_mldsa_size_lower_bound`: an all-ML-DSA-44 v2 transaction has size >= 42 + 3,766 n.
- `v2_all_mldsa_size_eq`: an all-ML-DSA-44 v2 transaction has size = message length + 3,734 * signature count.
- `four_mldsa44_signature_bytes`: 4 * 3,734 = 14,936. `four_mldsa44_signatures_exceed_12288`.
- `no_v2_with_four_or_more_mldsa44_fits_12288`: no v2 transaction with 4+ ML-DSA-44 signers fits in 12,288 bytes.
- `three_mldsa44_signature_bytes`: 3 * 3,734 = 11,202. `no_v2_with_three_or_more_mldsa44_fits_8192`.
- `min_sizes_1_2_3_4`, `min_size_lower_bound`: minimum sizes 3,808 / 7,574 / 11,340 / 15,106 for 1..4 ML-DSA-44 signers (zero instructions).
- `single_mldsa44_message_room`: 12,288 - 3,734 = 8,554 and 8,192 - 3,734 = 4,458. `mldsa44_message_room_table`: 2 signers leave 4,820 (12,288) or 724 (8,192); 3 signers leave 1,086 (12,288).
- `two_mldsa44_fits_8192_iff`: a v2 transaction with 2 ML-DSA-44 signers has size <= 8,192 iff its message length is <= 724.
- `two_mldsa44_fits_12288_iff`: a v2 transaction with 2 ML-DSA-44 signers has size <= 12,288 iff its message length is <= 4,820.
- `legacy_first_byte_rejected`.

The lower-bound theorems assume the SIMD-0385 structural rules that the address list length equals NumAddresses, addresses are 32 bytes, the lifetime specifier is 32 bytes, NumAddresses >= required signatures, the signature count equals required signatures, and every typed signature is well-formed ML-DSA-44. The exact-size equation `v2_all_mldsa_size_eq` needs only a v2 format and well-formed ML-DSA-44 typed signatures. The two-signer iff theorems also require that the signature count equals the required-signature count and that this count is 2.

### Simd0792.lean
- `leaf_signature_len_ed25519 = 64`, `leaf_signature_len_mldsa44 = 2420`: SIMD-0759 entry hashing commits only to the `signature` field.
- `new_leaf_preimage_is_33`, `old_leaf_preimage_ed25519 = 65`, `old_leaf_preimage_mldsa44 = 2421`.
- `one_leaf_per_transaction`, `entry_leaf_count_after`: exactly one leaf per transaction after SIMD-0792.
- `new_leaf_bytes_constant`: every SIMD-0792 leaf preimage is 33 bytes.
- `new_leaf_input_is_message`, `transaction_is_message_then_signatures`, `new_leaf_input_ignores_signatures`: the SIMD-0792 leaf input is the serialized message, the prefix before the signatures, and does not change when only signatures change.
- `leaf_byte_delta_eq`, `leaf_byte_delta_uniform`, `delta_ed25519` (65k - 33), `delta_mldsa44` (2421k - 33).
- `reviewer_example_four_leaves_to_three`: the PR #792 review example, four signature leaves become three message-hash leaves.

"Leaf bytes" means Merkle leaf preimage length (1 domain byte + payload). Hash outputs are 32 bytes under both rules.

## Vectors

55 vectors in `vectors/conformance.json`:

| Category | Count | Coverage |
| --- | ---: | --- |
| header | 22 | valid v1, v2 Ed25519, v2 ML-DSA-44, config masks; empty; legacy first byte; version bytes 0x80 / 0x83 / 0xff; fee payer readonly; zero required signatures; too few addresses; 13 signers; priority-fee half mask; reserved mask bit; heap size 0 (v1, v2); truncated prefix; truncated signature; trailing bytes (v1, v2); truncated ML-DSA-44; unknown scheme 0x02 |
| size-boundary | 10 | v1 and v2 (Ed25519 typed) at 8,192 / 8,193 / 12,288 / 12,289; v2 single ML-DSA-44 with 8,554 and 8,555-byte messages |
| mldsa44-signer-count | 6 | 1 / 2 / 3 / 4 ML-DSA-44 signers at minimum size (3,844 / 7,610 / 11,376 / 15,142 B with one instruction and one program address); 2 and 3 signers filled to 12,288 B |
| compact-u16 | 16 | canonical 0, 1, 127, 128, 16,383, 16,384, 65,535; empty, truncated, alias, third-byte continuation, overflow |
| live-fixture | 1 | live Edgenet v2 transaction, slot 2118255, 4,126 B, message 392 B, one ML-DSA-44 typed signature |

Each transaction vector records the expected and model outcome under SIMD-0791 inactive (8,192) and active (12,288), decoded fields, round-trip equality, and entry-leaf counts and preimage bytes before and after SIMD-0792. Ed25519 signatures, lifetime specifiers and padding are deterministic zeros. Synthetic ML-DSA-44 typed signatures carry real public keys, canonical bumps and derived signer addresses from the live fixture key, with zero signature bytes. The vectors test framing, structural sanitization and size, not cryptographic validity. The generator exits non-zero if any model outcome differs from the expected one, and reruns are byte-identical.

## Agave cross-check

All 39 transaction vectors agree with agave-transaction-view on framing, sanitization outcome, version, signature count and message length, allowing for stage differences recorded in `crosscheck/crosscheck.log`:
- Invalid config masks are rejected while parsing by Rust, and at sanitization by the Lean model. Both reject.
- transaction-view does not enforce the 12-signature cap or the SIMD-0385 heap-size value check; the runtime limits do. The Lean model enforces both.
- transaction-view does not enforce the SIMD-0791 byte-size limit, so size verdicts come from the Lean model and the SIMD-0791 table only.

The 16 compact-u16 vectors were not run through the Rust short-vec decoder; they are checked against the rules in short-vec 3.3.0 by the Lean decoder.

## Scope and limits

- Cryptographic verification is not modelled: Ed25519 / ML-DSA-44 signature checks, typed signer address derivation, and the off-curve check are out of scope. The ML-DSA-44 signer addresses in the vectors were precomputed with Kit.
- blake3 and sha256 are not computed. SIMD-0792 is modelled at the level of leaf inputs and preimage lengths.
- The account-lock limit (64, later 96 / 128 under SIMD-0596 / SIMD-0743) is not enforced; SIMD-0791 says it is enforced independently of size.
- Rejecting reserved config-mask bits above bit 4 and rejecting program index 0 (the fee payer as program) are agave-transaction-view rules that the SIMD-0385 text does not state. The reserved-bit rule is included in `sanitize` and labelled as an implementation rule; the program-index rule is not enforced by the Lean sanitizer, and generated vectors avoid program index 0.
- Legacy and v0 transactions are only classified by first byte and by the 1,232-byte limit; their full layout is not modelled.

## License

MIT. See [LICENSE](LICENSE).
