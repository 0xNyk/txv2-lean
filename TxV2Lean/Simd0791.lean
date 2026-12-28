/-
  TxV2Lean.Simd0791

  Size bounds for SIMD-0791 ("Increase TxV1 and TxV2 Size Limit to 12 KiB",
  PR #791, commit 000fcbea), which raises the shared v1/v2 limit from 8,192 to
  12,288 bytes, together with the SIMD-0759 typed-signature sizes.

  Primary-source exact:
  * limits 8192 / 12288 and the conformance rows 8192, 8193, 12288, 12289,
    legacy/v0 1232 / 1233: SIMD-0791 tables.
  * typed signature sizes 65 (Ed25519) and 3,734 (ML-DSA-44): SIMD-0759.
  * "single ML-DSA-44 signer ... leaving 8554 bytes for the message": SIMD-0791.
-/
import TxV2Lean.Format

namespace TxV2Lean
namespace Simd0791

/-! ## Limits -/

inductive TxFormat where
  | legacy
  | v0
  | v1
  | v2
  deriving Repr, DecidableEq, BEq

/-- Applicable maximum serialized size. SIMD-0791 table (assumes SIMD-0742 active):
    legacy/v0 = 1232 either way; v1/v2 = 8192 inactive, 12288 active. -/
def sizeLimit : TxFormat → Bool → Nat
  | .legacy, _ => limitLegacyV0
  | .v0, _ => limitLegacyV0
  | .v1, false => limitShared8192
  | .v2, false => limitShared8192
  | .v1, true => limitShared12288
  | .v2, true => limitShared12288

/-- Size check: exceeding the applicable limit is a sanitization failure. -/
def sizeAccepted (f : TxFormat) (featureActive : Bool) (bytes : Nat) : Bool :=
  bytes ≤ sizeLimit f featureActive

theorem shared_limit (featureActive : Bool) :
    sizeLimit .v1 featureActive = sizeLimit .v2 featureActive := by
  cases featureActive <;> rfl

theorem legacy_v0_unchanged (featureActive : Bool) :
    sizeLimit .legacy featureActive = 1232 ∧ sizeLimit .v0 featureActive = 1232 := by
  cases featureActive <;> exact ⟨rfl, rfl⟩

theorem limit_increase_is_fifty_percent : limitShared12288 * 2 = limitShared8192 * 3 := by decide

/-! ## SIMD-0791 conformance table, proved row by row -/

theorem conformance_8192 :
    sizeAccepted .v1 false 8192 = true ∧ sizeAccepted .v1 true 8192 = true ∧
    sizeAccepted .v2 false 8192 = true ∧ sizeAccepted .v2 true 8192 = true := by decide

theorem conformance_8193 :
    sizeAccepted .v1 false 8193 = false ∧ sizeAccepted .v1 true 8193 = true ∧
    sizeAccepted .v2 false 8193 = false ∧ sizeAccepted .v2 true 8193 = true := by decide

theorem conformance_12288 :
    sizeAccepted .v1 false 12288 = false ∧ sizeAccepted .v1 true 12288 = true ∧
    sizeAccepted .v2 false 12288 = false ∧ sizeAccepted .v2 true 12288 = true := by decide

theorem conformance_12289 :
    sizeAccepted .v1 false 12289 = false ∧ sizeAccepted .v1 true 12289 = false ∧
    sizeAccepted .v2 false 12289 = false ∧ sizeAccepted .v2 true 12289 = false := by decide

theorem conformance_legacy_v0 :
    sizeAccepted .legacy false 1232 = true ∧ sizeAccepted .legacy true 1232 = true ∧
    sizeAccepted .v0 false 1232 = true ∧ sizeAccepted .v0 true 1232 = true ∧
    sizeAccepted .legacy false 1233 = false ∧ sizeAccepted .legacy true 1233 = false ∧
    sizeAccepted .v0 false 1233 = false ∧ sizeAccepted .v0 true 1233 = false := by decide

/-! ## Serialized size of a parsed transaction -/

/-- Serialized size of a decoded transaction, counted from the version byte
    through the end of Signatures / TypedSignatures (SIMD-0791). -/
def txSize (tx : Transaction) : Nat := (encodeTransaction tx).length

theorem txSize_eq (tx : Transaction) :
    txSize tx = (encodeMessage tx.message).length + (encodeSignatures tx).length := by
  simp [txSize, encodeTransaction]

def formatOf : Format → TxFormat
  | .v1 => .v1
  | .v2 => .v2

/-- The SIMD-0791 size check applied to a decoded transaction. -/
def txSizeAccepted (tx : Transaction) (featureActive : Bool) : Bool :=
  sizeAccepted (formatOf tx.format) featureActive (txSize tx)

/-! ## Typed signature sizes -/

theorem mldsa44_typed_signature_bytes : Scheme.mldsa44.typedLen = 2420 + 1312 + 1 + 1 := by decide
theorem ed25519_typed_signature_bytes : Scheme.ed25519.typedLen = 65 := ed25519_typed_len

theorem typed_signatures_length (ss : List TypedSig) (h : ∀ s ∈ ss, s.WF) :
    ((ss.map encodeTypedSig).flatten).length = (ss.map fun s => s.scheme.typedLen).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs := encodeTypedSig_length s (h s (by simp))
    have hss := ih (fun t ht => h t (by simp [ht]))
    simp [hs, hss]

theorem all_mldsa_length (ss : List TypedSig) (h : ∀ s ∈ ss, s.WF)
    (hm : ∀ s ∈ ss, s.scheme = .mldsa44) :
    ((ss.map encodeTypedSig).flatten).length = 3734 * ss.length := by
  rw [typed_signatures_length ss h]
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs : s.scheme = .mldsa44 := hm s (by simp)
    have := ih (fun t ht => h t (by simp [ht])) (fun t ht => hm t (by simp [ht]))
    simp [hs, this, mldsa44_typed_len]
    omega

/-- Fixed v1/v2 prefix through NumAddresses: 1 + 3 + 4 + 32 + 1 + 1 = 42 bytes. -/
def fixedPrefixLen : Nat := 42

theorem message_length_lower_bound (m : Message) (hl : m.lifetime.length = 32)
    (h : m.addresses.length = m.numAddresses)
    (ha : ∀ a ∈ m.addresses, a.length = 32) :
    fixedPrefixLen + 32 * m.numAddresses ≤ (encodeMessage m).length := by
  have hflat : m.addresses.flatten.length = 32 * m.addresses.length := by
    have key : ∀ xs : List Bytes, (∀ a ∈ xs, a.length = 32) →
        xs.flatten.length = 32 * xs.length := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hxs
        have ha' := hxs a (by simp)
        have := ih (fun b hb => hxs b (by simp [hb]))
        simp [ha', this]
        omega
    exact key m.addresses ha
  simp only [encodeMessage, List.length_cons, List.length_append, encU32LE_length, fixedPrefixLen]
  rw [hflat, h]
  omega

/-- Any v2 transaction whose typed signatures are all ML-DSA-44 has size at least
    42 + 32 * n + 3734 * n, where n is the number of required signatures, provided
    the address list has at least n entries (a SIMD-0385 sanitization rule). -/
theorem v2_all_mldsa_size_lower_bound (tx : Transaction) (hfmt : tx.format = .v2)
    (hlife : tx.message.lifetime.length = 32)
    (haddrLen : tx.message.addresses.length = tx.message.numAddresses)
    (haddr : ∀ a ∈ tx.message.addresses, a.length = 32)
    (hn : tx.message.numRequiredSignatures ≤ tx.message.numAddresses)
    (hcount : tx.v2Signatures.length = tx.message.numRequiredSignatures)
    (hwf : ∀ s ∈ tx.v2Signatures, s.WF)
    (hm : ∀ s ∈ tx.v2Signatures, s.scheme = .mldsa44) :
    42 + 3766 * tx.message.numRequiredSignatures ≤ txSize tx := by
  have hmsg := message_length_lower_bound tx.message hlife haddrLen haddr
  have hsig := all_mldsa_length tx.v2Signatures hwf hm
  have hsize : txSize tx = (encodeMessage tx.message).length +
      ((tx.v2Signatures.map encodeTypedSig).flatten).length := by
    simp [txSize, encodeTransaction, encodeSignatures, hfmt]
  rw [hsize, hsig, hcount]
  simp only [fixedPrefixLen] at hmsg
  have := Nat.mul_le_mul_left 32 hn
  generalize tx.message.numRequiredSignatures = n at *
  omega

/-- Exact serialized size of a v2 transaction whose typed signatures are all
    ML-DSA-44: the message plus 3,734 bytes per typed signature. -/
theorem v2_all_mldsa_size_eq (tx : Transaction) (hfmt : tx.format = .v2)
    (hwf : ∀ s ∈ tx.v2Signatures, s.WF)
    (hm : ∀ s ∈ tx.v2Signatures, s.scheme = .mldsa44) :
    txSize tx = (encodeMessage tx.message).length + 3734 * tx.v2Signatures.length := by
  have hsize : txSize tx = (encodeMessage tx.message).length +
      ((tx.v2Signatures.map encodeTypedSig).flatten).length := by
    simp [txSize, encodeTransaction, encodeSignatures, hfmt]
  rw [hsize, all_mldsa_length tx.v2Signatures hwf hm]

/-! ## ML-DSA-44 signer-count thresholds -/

/-- Signature bytes alone: four ML-DSA-44 typed signatures exceed 12,288. -/
theorem four_mldsa44_signatures_exceed_12288 : 12288 < 4 * Scheme.mldsa44.typedLen := by decide

theorem four_mldsa44_signature_bytes : 4 * Scheme.mldsa44.typedLen = 14936 := by decide

/-- Three ML-DSA-44 typed signatures exceed 8,192. -/
theorem three_mldsa44_signatures_exceed_8192 : 8192 < 3 * Scheme.mldsa44.typedLen := by decide

theorem three_mldsa44_signature_bytes : 3 * Scheme.mldsa44.typedLen = 11202 := by decide

theorem two_mldsa44_signature_bytes : 2 * Scheme.mldsa44.typedLen = 7468 := by decide

/-- No v2 transaction with 4 or more ML-DSA-44 signers fits in 12,288 bytes. -/
theorem no_v2_with_four_or_more_mldsa44_fits_12288 (tx : Transaction) (hfmt : tx.format = .v2)
    (hlife : tx.message.lifetime.length = 32)
    (haddrLen : tx.message.addresses.length = tx.message.numAddresses)
    (haddr : ∀ a ∈ tx.message.addresses, a.length = 32)
    (hn : tx.message.numRequiredSignatures ≤ tx.message.numAddresses)
    (hcount : tx.v2Signatures.length = tx.message.numRequiredSignatures)
    (hwf : ∀ s ∈ tx.v2Signatures, s.WF)
    (hm : ∀ s ∈ tx.v2Signatures, s.scheme = .mldsa44)
    (hfour : 4 ≤ tx.message.numRequiredSignatures) :
    12288 < txSize tx := by
  have := v2_all_mldsa_size_lower_bound tx hfmt hlife haddrLen haddr hn hcount hwf hm
  have := Nat.mul_le_mul_left 3766 hfour
  omega

/-- No v2 transaction with 3 or more ML-DSA-44 signers fits in 8,192 bytes. -/
theorem no_v2_with_three_or_more_mldsa44_fits_8192 (tx : Transaction) (hfmt : tx.format = .v2)
    (hlife : tx.message.lifetime.length = 32)
    (haddrLen : tx.message.addresses.length = tx.message.numAddresses)
    (haddr : ∀ a ∈ tx.message.addresses, a.length = 32)
    (hn : tx.message.numRequiredSignatures ≤ tx.message.numAddresses)
    (hcount : tx.v2Signatures.length = tx.message.numRequiredSignatures)
    (hwf : ∀ s ∈ tx.v2Signatures, s.WF)
    (hm : ∀ s ∈ tx.v2Signatures, s.scheme = .mldsa44)
    (hthree : 3 ≤ tx.message.numRequiredSignatures) :
    8192 < txSize tx := by
  have := v2_all_mldsa_size_lower_bound tx hfmt hlife haddrLen haddr hn hcount hwf hm
  have := Nat.mul_le_mul_left 3766 hthree
  omega

/-- Minimum serialized size of a structurally valid v2 transaction with n
    ML-DSA-44 signers: 42-byte prefix, n addresses, no config, no instructions. -/
def minV2AllMldsaSize (n : Nat) : Nat := 42 + 32 * n + 3734 * n

theorem min_sizes_1_2_3_4 :
    minV2AllMldsaSize 1 = 3808 ∧ minV2AllMldsaSize 2 = 7574 ∧
    minV2AllMldsaSize 3 = 11340 ∧ minV2AllMldsaSize 4 = 15106 := by decide

theorem min_size_lower_bound (tx : Transaction) (hfmt : tx.format = .v2)
    (hlife : tx.message.lifetime.length = 32)
    (haddrLen : tx.message.addresses.length = tx.message.numAddresses)
    (haddr : ∀ a ∈ tx.message.addresses, a.length = 32)
    (hn : tx.message.numRequiredSignatures ≤ tx.message.numAddresses)
    (hcount : tx.v2Signatures.length = tx.message.numRequiredSignatures)
    (hwf : ∀ s ∈ tx.v2Signatures, s.WF)
    (hm : ∀ s ∈ tx.v2Signatures, s.scheme = .mldsa44) :
    minV2AllMldsaSize tx.message.numRequiredSignatures ≤ txSize tx := by
  have := v2_all_mldsa_size_lower_bound tx hfmt hlife haddrLen haddr hn hcount hwf hm
  simp only [minV2AllMldsaSize]
  generalize tx.message.numRequiredSignatures = n at *
  omega

/-- Largest message that fits beside n ML-DSA-44 typed signatures under `limit`. -/
def maxMessageForMldsa (limit n : Nat) : Nat := limit - n * 3734

/-- SIMD-0791 motivation: one ML-DSA-44 typed signature (3,734 B) leaves 8,554
    bytes for the message under 12,288, and 4,458 under 8,192. -/
theorem single_mldsa44_message_room :
    maxMessageForMldsa 12288 1 = 8554 ∧ maxMessageForMldsa 8192 1 = 4458 := by decide

theorem mldsa44_message_room_table :
    maxMessageForMldsa 12288 2 = 4820 ∧ maxMessageForMldsa 12288 3 = 1086 ∧
    maxMessageForMldsa 8192 2 = 724 := by decide

/-- Two ML-DSA-44 signers, 8,192-byte limit (SIMD-0791 inactive): the transaction
    fits exactly when its message is at most 724 bytes. -/
theorem two_mldsa44_fits_8192_iff (tx : Transaction) (hfmt : tx.format = .v2)
    (hcount : tx.v2Signatures.length = tx.message.numRequiredSignatures)
    (hwf : ∀ s ∈ tx.v2Signatures, s.WF)
    (hm : ∀ s ∈ tx.v2Signatures, s.scheme = .mldsa44)
    (htwo : tx.message.numRequiredSignatures = 2) :
    txSize tx ≤ 8192 ↔ (encodeMessage tx.message).length ≤ 724 := by
  rw [v2_all_mldsa_size_eq tx hfmt hwf hm, hcount, htwo]
  omega

/-- Two ML-DSA-44 signers, 12,288-byte limit (SIMD-0791 active): the transaction
    fits exactly when its message is at most 4,820 bytes. -/
theorem two_mldsa44_fits_12288_iff (tx : Transaction) (hfmt : tx.format = .v2)
    (hcount : tx.v2Signatures.length = tx.message.numRequiredSignatures)
    (hwf : ∀ s ∈ tx.v2Signatures, s.WF)
    (hm : ∀ s ∈ tx.v2Signatures, s.scheme = .mldsa44)
    (htwo : tx.message.numRequiredSignatures = 2) :
    txSize tx ≤ 12288 ↔ (encodeMessage tx.message).length ≤ 4820 := by
  rw [v2_all_mldsa_size_eq tx hfmt hwf hm, hcount, htwo]
  omega

/-! ## Legacy / v0 compact-u16 signature count is not a v1/v2 concern -/

/-- A first byte below 128 is legacy/v0 framing, never v1/v2. -/
theorem legacy_first_byte_rejected (b : UInt8) (bs : Bytes) (h : b.toNat < 128) :
    decodeTransaction (b :: bs) = .error .legacyOrV0 := by
  have : b.toNat / 128 = 0 := Nat.div_eq_of_lt h
  simp [decodeTransaction, this]

end Simd0791
end TxV2Lean
