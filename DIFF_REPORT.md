# txv2-diff: differential report

Updated 2026-12-27 (CET), after adding the SIMD-0385 heap-size check to the Lean sanitizer and real ML-DSA-44 typed-signer addresses to the synthetic ML-DSA-44 vectors.

Inputs: the 39 transaction vectors in `vectors/conformance.json` (the 16 compact-u16 vectors are legacy/v0 length prefixes, not transaction decodes), plus 4 supplemental mutations of the live Edgenet v2 fixture.

## Implementations

| Label | Implementation | Version / commit | Entry point | Enforces |
| --- | --- | --- | --- | --- |
| Lean | txv2-lean model | Lean 4.36.0 | result stored in `vectors/conformance.json` | framing, SIMD-0385 sanitization including heap size, SIMD-0791 size (inactive 8,192 / active 12,288) |
| Agave | agave-transaction-view | 10.1.0 @ `c166a83a` | `try_new_unsanitized`, `try_new_sanitized` | framing and structural sanitization; not the 12-signature cap, heap-size values, or byte-size limits |
| Kit | `@solana/kit` | `8.7.0-experimental-20261222145545` (bundled with the web3.js preview) | `getTransactionDecoder()` | wire decoding only |
| web3.js | `@solana/web3.js` | `4.0.0-experimental-20261223183733` | v1: `VersionedTransaction.deserialize`; v2: `TransactionV2.from(bytes, { sizeLimit })` at 8,192 and 12,288 | v2: size limit, signer count 1..12, reserved mask bits, typed-signer address derivation |
| Firedancer | `fd_txn_parse` | PR #13202 "firedancer: txn v2 + typed transaction signers", head `d6512209ff3b1dacc88d6675a3221869b4113a74`, draft, open, unmerged | standalone C harness `crosscheck/firedancer/fd_harness` | framing, sanitization including heap-size values, 12-signature cap, `FD_TXN_MTU` = 8,192 |

## Changes since the previous report

- The Lean sanitizer now rejects a transaction whose config bit 4 is set and whose heap-size value is not a multiple of 1 KiB in [32 KiB, 256 KiB] (SIMD-0385). `hdr-v1-config-mask-0x1f` and `hdr-v2-config-mask-0x1c` now expect and get `reject:sanitize:heapSizeInvalid`, matching Firedancer.
- All synthetic ML-DSA-44 typed signatures now carry real public keys (the live Edgenet fixture key, first byte increased per signer), the canonical bump, and the derived signer address. This covers the 7 vectors web3.js previously rejected for address derivation, plus the oversize ML-DSA-44 vectors and the malformed v2 trailing / truncated ML-DSA-44 vectors, so those now fail for their intended reason. `hdr-v2-trailing-byte` is now rejected by web3.js with "Found 1 trailing bytes after the typed signatures".

## Firedancer #13202

PR #13202 implements TxV2 wire framing. `src/ballet/txn/fd_txn_parse.c` accepts version bytes 0x81 and 0x82 and walks v2 typed signatures by scheme (Ed25519 65 B, ML-DSA-44 3,734 B, other schemes rejected). `src/ballet/txn/fd_txn_v2.h` adds typed-signer address derivation and `fd_txn_v2_sig_verify`. `src/ballet/mldsa44/fd_mldsa44.c` is a stub: `fd_mldsa44_verify` returns success without checking. The PR is a draft. The parser is fetched by commit with `crosscheck/fetch-deps.sh` and compiled with the harness.

## Counts over the 39 transaction vectors

| Comparison | Agree | Differ | Differences |
| --- | ---: | ---: | --- |
| Agave sanitized vs Lean structural | 36 | 3 | two heap-size vectors and `hdr-v1-13-signers`: transaction-view leaves heap size and the 12-signature cap to runtime limits |
| Kit decode vs Lean structural | 30 | 9 | two heap-size vectors; four sanitization-only vectors; `hdr-v1-config-mask-bit0-only`, `hdr-v1-truncated-signature`, `hdr-v1-trailing-byte` |
| web3.js @12,288 vs Lean verdict with SIMD-0791 active | 33 | 6 | two heap-size vectors; `hdr-v1-fee-payer-readonly`, `hdr-v1-addresses-too-few`, `hdr-v1-13-signers`; `size-v1-12289` (v1 deserialize has no size limit) |
| web3.js @8,192 vs Lean verdict with SIMD-0791 inactive | 31 | 8 | the same, plus `size-v1-8193` and `size-v1-12288` |
| Firedancer vs Lean verdict with SIMD-0791 inactive | 39 | 0 | none |

"Lean structural" is parse plus sanitization without the byte-size limit. Where an implementation accepted a vector and Lean parsed it, version, signature count and message length matched Lean in every case.

Previous counts, before these changes: Agave 38/39, Kit 32/39, web3.js active 28/39, web3.js inactive 30/39, Firedancer inactive 37/39. The web3.js counts rose because the ML-DSA-44 fixtures now pass address derivation. The Agave, Kit and Firedancer counts moved because Lean now rejects the two heap-size vectors that Agave transaction-view and Kit accept, while Firedancer already rejected them.

Supplemental probes: trailing byte, truncated signature and unknown scheme on the live fixture are rejected by Agave, Kit, web3.js and Firedancer. The live fixture relabelled as v1 is rejected by Agave, web3.js and Firedancer and accepted by Kit.

## Findings

### Kit `getTransactionDecoder` accepts malformed v1 bytes
1. `hdr-v1-truncated-signature`: Kit accepts. The missing signature byte shortens the message instead of failing.
2. `hdr-v1-trailing-byte`: Kit accepts. The extra byte is absorbed into `messageBytes` (111 B, of which the message decoder consumes 110).
3. Supplemental `live-relabelled-v1`: Kit accepts the relabelled v2 transaction as v1 with a 4,062 B message, of which the message decoder consumes 392 B. Re-encoding returns the same bytes. SIMD-0385 requires exactly 64 signature bytes per signer and no trailing data.
4. `hdr-v1-config-mask-bit0-only`: Kit accepts a priority-fee mask with only bit 0 set. SIMD-0385 requires bits 0 and 1 to be both set or both clear.

Kit rejects the same malformations in v2.

### Kit decodes, but does not sanitize
Kit accepts `hdr-v1-fee-payer-readonly`, `hdr-v2-zero-required-signatures`, `hdr-v1-addresses-too-few`, `hdr-v1-13-signers` and the two heap-size vectors. These are sanitization rules, so this is a scope difference rather than a framing bug.

### Kit rejects the reserved-mask vector for the wrong reason
`hdr-v2-config-mask-reserved-bit5` is rejected with "Codec [typedSignature] expected 3734 bytes, got 90". Kit counts config-value slots only for bits 0..4, skips the slot written for bit 5, and ends the message at the program index 0x01, which it reads as an ML-DSA-44 scheme byte. The rejection matches the other implementations, but the error is misleading.

### web3.js
- With real typed-signer addresses, web3.js accepts every well-formed synthetic ML-DSA-44 vector that is within its size limit.
- `TransactionV2.from` enforces its `sizeLimit` and matches the SIMD-0791 rows for v2.
- v1 `VersionedTransaction.deserialize` enforces no byte-size limit and accepts v1 at 8,193, 12,288 and 12,289 B. It accepts `hdr-v1-fee-payer-readonly`, `hdr-v1-addresses-too-few`, `hdr-v1-13-signers` and the heap-size vectors. It rejects v2 with "Invalid transaction discriminator 130", so v2 goes through `TransactionV2.from`.

### Firedancer PR #13202
- `FD_TXN_MTU` is 8,192 in the PR head, so vectors above 8,192 B are rejected, including those SIMD-0791 accepts once active. There is no 12,288 path yet.
- Firedancer enforces the heap-size value rule, the 12-signature cap and the structural sanitization rules during parse. It now agrees with the Lean verdict under SIMD-0791 inactive on all 39 vectors.

### Agave
39/39 agree with Lean in `crosscheck/crosscheck.log`, allowing for documented stage differences: config masks rejected at parse; the 12-signature cap and the heap-size value check left to runtime limits; no SIMD-0791 size check.

## Matrix

| Vector | Bytes | Lean structural | Lean, SIMD-0791 inactive | Lean, SIMD-0791 active | Agave sanitized | Kit decode | web3.js @8192 | web3.js @12288 | Firedancer #13202 |
|---|---:|---|---|---|---|---|---|---|---|
| hdr-v1-minimal | 174 | accept | accept | accept | accept | accept | accept | accept | accept |
| hdr-v2-ed25519-minimal | 175 | accept | accept | accept | accept | accept | accept | accept | accept |
| hdr-v2-mldsa44-minimal | 3844 | accept | accept | accept | accept | accept | accept | accept | accept |
| hdr-v1-config-mask-0x1f | 200 | reject | reject | reject | accept | accept | accept | accept | reject |
| hdr-v2-config-mask-0x1c | 200 | reject | reject | reject | accept | accept | accept | accept | reject |
| hdr-empty | 0 | reject | reject | reject | reject | reject | reject | reject | reject |
| hdr-legacy-first-byte-0x01 | 3 | reject | reject | reject | reject | reject | reject | reject | reject |
| hdr-version-0x80 | 174 | reject | reject | reject | reject | reject | reject | reject | reject |
| hdr-version-0x83 | 174 | reject | reject | reject | reject | reject | reject | reject | reject |
| hdr-version-0xff | 175 | reject | reject | reject | reject | reject | reject | reject | reject |
| hdr-v1-fee-payer-readonly | 174 | reject | reject | reject | reject | accept | accept | accept | reject |
| hdr-v2-zero-required-signatures | 110 | reject | reject | reject | reject | accept | reject | reject | reject |
| hdr-v1-addresses-too-few | 300 | reject | reject | reject | reject | accept | accept | accept | reject |
| hdr-v1-13-signers | 1400 | reject | reject | reject | accept | accept | accept | accept | reject |
| hdr-v1-config-mask-bit0-only | 200 | reject | reject | reject | reject | accept (message not fully consumed) | reject | reject | reject |
| hdr-v2-config-mask-reserved-bit5 | 200 | reject | reject | reject | reject | reject | reject | reject | reject |
| hdr-v1-truncated-prefix | 20 | reject | reject | reject | reject | reject | reject | reject | reject |
| hdr-v1-truncated-signature | 173 | reject | reject | reject | reject | accept (message not fully consumed) | reject | reject | reject |
| hdr-v1-trailing-byte | 175 | reject | reject | reject | reject | accept (message not fully consumed) | reject | reject | reject |
| hdr-v2-trailing-byte | 3845 | reject | reject | reject | reject | reject | reject | reject | reject |
| hdr-v2-truncated-mldsa44 | 3843 | reject | reject | reject | reject | reject | reject | reject | reject |
| hdr-v2-unknown-scheme-0x02 | 175 | reject | reject | reject | reject | reject | reject | reject | reject |
| size-v1-8192 | 8192 | accept | accept | accept | accept | accept | accept | accept | accept |
| size-v1-8193 | 8193 | accept | reject | accept | accept | accept | accept | accept | reject |
| size-v1-12288 | 12288 | accept | reject | accept | accept | accept | accept | accept | reject |
| size-v1-12289 | 12289 | accept | reject | reject | accept | accept | accept | accept | reject |
| size-v2-8192 | 8192 | accept | accept | accept | accept | accept | accept | accept | accept |
| size-v2-8193 | 8193 | accept | reject | accept | accept | accept | reject | accept | reject |
| size-v2-12288 | 12288 | accept | reject | accept | accept | accept | reject | accept | reject |
| size-v2-12289 | 12289 | accept | reject | reject | accept | accept | reject | reject | reject |
| v2-mldsa44-1-message-8554 | 12288 | accept | reject | accept | accept | accept | reject | accept | reject |
| v2-mldsa44-1-message-8555 | 12289 | accept | reject | reject | accept | accept | reject | reject | reject |
| v2-mldsa44-1-signers-minimal | 3844 | accept | accept | accept | accept | accept | accept | accept | accept |
| v2-mldsa44-2-signers-minimal | 7610 | accept | accept | accept | accept | accept | accept | accept | accept |
| v2-mldsa44-3-signers-minimal | 11376 | accept | reject | accept | accept | accept | reject | accept | reject |
| v2-mldsa44-4-signers-minimal | 15142 | accept | reject | reject | accept | accept | reject | reject | reject |
| v2-mldsa44-2-signers-at-12288 | 12288 | accept | reject | accept | accept | accept | reject | accept | reject |
| v2-mldsa44-3-signers-at-12288 | 12288 | accept | reject | accept | accept | accept | reject | accept | reject |
| live-edgenet-slot-2118255-v2 | 4126 | accept | accept | accept | accept | accept | accept | accept | accept |
| live-trailing-byte | 4127 | n/a | n/a | n/a | reject | reject | reject | reject | reject |
| live-truncated-signature | 4125 | n/a | n/a | n/a | reject | reject | reject | reject | reject |
| live-unknown-scheme-0x02 | 4126 | n/a | n/a | n/a | reject | reject | reject | reject | reject |
| live-relabelled-v1 | 4126 | n/a | n/a | n/a | reject | accept (message not fully consumed) | reject | reject | reject |

## Reproduce

```bash
crosscheck/fetch-deps.sh
cd crosscheck && npm install
./target/debug/txv2-crosscheck ../vectors/conformance.json
node txv2-diff.mjs
```
