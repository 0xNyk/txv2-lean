/-
  TxV2Lean.Simd0792

  Entry-leaf byte accounting for SIMD-0792 "Message Hash Entry Leaves"
  (PR #792, head commit 80451e89).

  Primary-source exact (SIMD-0792):
  * before: one leaf `sha256(0x00 || signature)` per signature;
  * after: exactly one leaf per transaction, `sha256(0x00 || message_hash)`,
    with message hash = `blake3("solana-tx-message-v1" || message)`;
  * inner nodes `sha256(0x01 || left || right)` unchanged.
  Primary-source exact (SIMD-0759 "Entry hashing"): for v2, each typed
  signature contributes only its `signature` field as a leaf; scheme, bump and
  public key are not hashed. So leaf signature bytes are Ed25519 64 and
  ML-DSA-44 2,420.

  "Leaf bytes" below means the Merkle leaf PREIMAGE length (domain byte +
  payload). Hash outputs are 32 bytes either way and are not counted.
-/
import TxV2Lean.Format

namespace TxV2Lean
namespace Simd0792

/-- Domain separator byte of a Merkle leaf. -/
def leafDomainLen : Nat := 1
/-- Length of a message hash (blake3 output). -/
def messageHashLen : Nat := 32

/-- Bytes of a typed signature that SIMD-0759 commits to in an entry leaf:
    only the `signature` field. -/
def leafSignatureLen (s : TypedSig) : Nat := s.signature.length

theorem leaf_signature_len_ed25519 (s : TypedSig) (h : s.WF) (hs : s.scheme = .ed25519) :
    leafSignatureLen s = 64 := by
  have := h.2.2
  simp [leafSignatureLen, this, hs, Scheme.sigLen, ed25519SigLen]

theorem leaf_signature_len_mldsa44 (s : TypedSig) (h : s.WF) (hs : s.scheme = .mldsa44) :
    leafSignatureLen s = 2420 := by
  have := h.2.2
  simp [leafSignatureLen, this, hs, Scheme.sigLen, mldsa44SigLen]

/-- Pre-0792 leaf preimage length for one signature: `0x00 || signature`. -/
def oldLeafPreimageLen (sigLen : Nat) : Nat := leafDomainLen + sigLen

/-- SIMD-0792 leaf preimage length: `0x00 || message_hash`. -/
def newLeafPreimageLen : Nat := leafDomainLen + messageHashLen

theorem new_leaf_preimage_is_33 : newLeafPreimageLen = 33 := by decide

theorem old_leaf_preimage_ed25519 : oldLeafPreimageLen 64 = 65 := by decide
theorem old_leaf_preimage_mldsa44 : oldLeafPreimageLen 2420 = 2421 := by decide

/-- Entry hashing rule selection. -/
inductive LeafRule where
  /-- Today, and SIMD-0759 entry hashing: one leaf per signature. -/
  | signatureLeaves
  /-- SIMD-0792: one leaf per transaction from the message hash. -/
  | messageHashLeaves
  deriving Repr, DecidableEq

/-- Signature-leaf payload of one transaction, as a list of byte strings.
    v1: each bare signature. v2: only the `signature` field of each typed signature. -/
def signatureLeafPayloads (tx : Transaction) : List Bytes :=
  match tx.format with
  | .v1 => tx.v1Signatures
  | .v2 => tx.v2Signatures.map fun s => s.signature

/-- Number of leaves a transaction contributes. -/
def leafCount (rule : LeafRule) (tx : Transaction) : Nat :=
  match rule with
  | .signatureLeaves => (signatureLeafPayloads tx).length
  | .messageHashLeaves => 1

/-- Total leaf preimage bytes a transaction contributes. -/
def leafPreimageBytes (rule : LeafRule) (tx : Transaction) : Nat :=
  match rule with
  | .signatureLeaves => ((signatureLeafPayloads tx).map (fun p => oldLeafPreimageLen p.length)).sum
  | .messageHashLeaves => newLeafPreimageLen

/-- Leaf count of an entry (entries without transactions have no leaves). -/
def entryLeafCount (rule : LeafRule) (txs : List Transaction) : Nat :=
  (txs.map (leafCount rule)).sum

def entryLeafPreimageBytes (rule : LeafRule) (txs : List Transaction) : Nat :=
  (txs.map (leafPreimageBytes rule)).sum

/-- SIMD-0792: exactly one leaf per transaction. -/
theorem one_leaf_per_transaction (tx : Transaction) :
    leafCount .messageHashLeaves tx = 1 := rfl

theorem entry_leaf_count_after (txs : List Transaction) :
    entryLeafCount .messageHashLeaves txs = txs.length := by
  induction txs with
  | nil => rfl
  | cons t ts ih =>
    simp [entryLeafCount, leafCount] at ih ⊢
    omega

/-- Under SIMD-0792 the leaf preimage of every transaction is exactly 33 bytes,
    whatever its signers and signature schemes. -/
theorem new_leaf_bytes_constant (tx : Transaction) :
    leafPreimageBytes .messageHashLeaves tx = 33 := rfl

/-- The SIMD-0792 leaf depends only on the message hash, and the message hash is
    computed from the serialized message, which is the transaction prefix before
    the signatures. Signature bytes are not an input. Modeled here by the fact
    that the leaf input of a transaction is its `messageBytes`. -/
def newLeafInput (tx : Transaction) : Bytes := messageBytes tx

theorem new_leaf_input_is_message (tx : Transaction) :
    newLeafInput tx = encodeMessage tx.message := rfl

theorem transaction_is_message_then_signatures (tx : Transaction) :
    encodeTransaction tx = newLeafInput tx ++ encodeSignatures tx := rfl

/-- Changing only the signatures of a transaction does not change the SIMD-0792
    leaf input. -/
theorem new_leaf_input_ignores_signatures (f : Format) (m : Message)
    (a b : List Bytes) (c d : List TypedSig) :
    newLeafInput { format := f, message := m, v1Signatures := a, v2Signatures := c } =
    newLeafInput { format := f, message := m, v1Signatures := b, v2Signatures := d } := rfl

theorem sum_old_leaves (xs : List Bytes) :
    (xs.map (fun p => oldLeafPreimageLen p.length)).sum = xs.length + (xs.map List.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, oldLeafPreimageLen, leafDomainLen] at ih ⊢
    omega

/-- Exact per-transaction leaf preimage byte delta (before minus after), as an
    integer because a single Ed25519 signer gives 65 - 33 > 0 but the formula is
    stated generally. -/
def leafByteDelta (tx : Transaction) : Int :=
  (leafPreimageBytes .signatureLeaves tx : Int) - (leafPreimageBytes .messageHashLeaves tx : Int)

theorem leaf_byte_delta_eq (tx : Transaction) :
    leafByteDelta tx =
      ((signatureLeafPayloads tx).length : Int) +
      (((signatureLeafPayloads tx).map List.length).sum : Int) - 33 := by
  simp only [leafByteDelta, leafPreimageBytes, newLeafPreimageLen, leafDomainLen, messageHashLen,
    sum_old_leaves]
  omega

/-- k signature leaves of equal length L: delta = k * (1 + L) - 33. -/
theorem leaf_byte_delta_uniform (tx : Transaction) (k L : Nat)
    (hk : (signatureLeafPayloads tx).length = k)
    (hL : ∀ p ∈ signatureLeafPayloads tx, p.length = L) :
    leafByteDelta tx = (k : Int) * (1 + L) - 33 := by
  rw [leaf_byte_delta_eq, hk]
  have hs : ((signatureLeafPayloads tx).map List.length).sum = k * L := by
    have key : ∀ xs : List Bytes, (∀ p ∈ xs, p.length = L) →
        (xs.map List.length).sum = xs.length * L := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hx
        have hx' := hx x (by simp)
        have := ih (fun p hp => hx p (by simp [hp]))
        simp [hx', this, Nat.succ_mul]
        omega
    rw [key _ hL, hk]
  rw [hs]
  have hc : ((k * (1 + L) : Nat) : Int) = (k : Int) + ((k * L : Nat) : Int) := by
    rw [Nat.mul_add, Nat.mul_one]; push_cast; rfl
  have hd : (k : Int) * (1 + (L : Int)) = ((k * (1 + L) : Nat) : Int) := by push_cast; rfl
  rw [hd, hc]
  skip

/-- v1 or v2 transaction with k Ed25519 signers: delta = 65k - 33. -/
theorem delta_ed25519 (tx : Transaction) (k : Nat)
    (hk : (signatureLeafPayloads tx).length = k)
    (hL : ∀ p ∈ signatureLeafPayloads tx, p.length = 64) :
    leafByteDelta tx = 65 * (k : Int) - 33 := by
  rw [leaf_byte_delta_uniform tx k 64 hk hL]
  omega

/-- v2 transaction with k ML-DSA-44 signers: delta = 2421k - 33. -/
theorem delta_mldsa44 (tx : Transaction) (k : Nat)
    (hk : (signatureLeafPayloads tx).length = k)
    (hL : ∀ p ∈ signatureLeafPayloads tx, p.length = 2420) :
    leafByteDelta tx = 2421 * (k : Int) - 33 := by
  rw [leaf_byte_delta_uniform tx k 2420 hk hL]
  omega

/-- Reviewer example on PR #792 (sam0x17): an entry with a single-signer v2, a
    two-signer legacy and a single-signer v1 goes from four leaves to three. -/
theorem reviewer_example_four_leaves_to_three (v2one legacyTwo v1one : Transaction)
    (h1 : (signatureLeafPayloads v2one).length = 1)
    (h2 : (signatureLeafPayloads legacyTwo).length = 2)
    (h3 : (signatureLeafPayloads v1one).length = 1) :
    entryLeafCount .signatureLeaves [v2one, legacyTwo, v1one] = 4 ∧
    entryLeafCount .messageHashLeaves [v2one, legacyTwo, v1one] = 3 := by
  simp [entryLeafCount, leafCount, h1, h2, h3]

end Simd0792
end TxV2Lean
