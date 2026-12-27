/-
  TxV2Lean.Format

  Formal wire-format model for Solana transaction formats v1 (SIMD-0385) and
  v2 (SIMD-0759), plus the compact-u16 ("short_vec") length codec used by the
  legacy and v0 formats.

  Primary sources (local copies):
  * SIMD-0385 Transaction V1 Format
      simd-0791-delta/spec/0385-transaction-v1.md
  * SIMD-0759 Typed Transaction Signers
      simd-0791-delta/spec/0759-typed-transaction-signers.md
  * SIMD-0791 Increase TxV1 and TxV2 Size Limit to 12 KiB (PR #791, commit 000fcbea)
      simd-0791-delta/spec/0791-increase-txv1-and-txv2-size-limit.md
  * SIMD-0792 Message Hash Entry Leaves (PR #792, commit 80451e89)
      simd-0792-measurement/sources/pr792.diff
  Implementation cross-reference (byte order, mask rules, compact-u16 rules):
  * agave-transaction-view @ c166a83a (blueshift-gg/agave-sdk)
  * typed-signature @ 68650ae7 (blueshift-gg/solana-sdk)
  * solana-short-vec 3.3.0

  Bytes are modelled as `List UInt8` so every codec lemma is a plain structural
  statement. No Mathlib, no custom axioms, no `sorry`.
-/

namespace TxV2Lean

abbrev Bytes := List UInt8

/-! ## Primary-source constants -/

/-- SIMD-0385 "VersionByte": v1 transactions use 129 (= 0x80 | 1). -/
def v1VersionByte : UInt8 := 129
/-- SIMD-0759 "Transaction format": v2 VersionByte is 130 (= 0x80 | 2). -/
def v2VersionByte : UInt8 := 130

/-- SIMD-0759 scheme 0x00 Ed25519: SIG_LEN 64. -/
def ed25519SigLen : Nat := 64
/-- SIMD-0759 scheme 0x01 ML-DSA-44: PK_LEN 1,312. -/
def mldsa44PkLen : Nat := 1312
/-- SIMD-0759 scheme 0x01 ML-DSA-44: SIG_LEN 2,420. -/
def mldsa44SigLen : Nat := 2420
/-- SIMD-0759 scheme 0x01 ML-DSA-44: BUMP_LEN 1. -/
def mldsa44BumpLen : Nat := 1

/-- SIMD-0385: original v1 transaction size limit 4096. -/
def limitV1Original : Nat := 4096
/-- SIMD-0742 / SIMD-0791 "feature inactive": shared v1 and v2 limit 8192. -/
def limitShared8192 : Nat := 8192
/-- SIMD-0791 "feature active": shared v1 and v2 limit 12288. -/
def limitShared12288 : Nat := 12288
/-- SIMD-0791: legacy and v0 stay at 1232. -/
def limitLegacyV0 : Nat := 1232

/-- SIMD-0385 constraints: signatures per transaction max 12. -/
def maxSignatures : Nat := 12
/-- SIMD-0385 constraints: num instructions max 64. -/
def maxInstructions : Nat := 64

/-! ## Byte reader -/

/-- Result of a parse: decoded value, bytes consumed, remaining bytes. -/
structure Parsed (α : Type) where
  val : α
  used : Nat
  rest : Bytes
  deriving Repr, DecidableEq

def readByte : Bytes → Option (Parsed UInt8)
  | [] => none
  | b :: bs => some ⟨b, 1, bs⟩

/-- Read exactly `n` bytes. -/
def readBytes : Nat → Bytes → Option (Parsed Bytes)
  | 0, bs => some ⟨[], 0, bs⟩
  | n + 1, bs =>
    match bs with
    | [] => none
    | b :: rest =>
      match readBytes n rest with
      | none => none
      | some p => some ⟨b :: p.val, p.used + 1, p.rest⟩

/-- Little-endian unsigned integer value of a byte list. -/
def leVal : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leVal bs

def readU16LE (bs : Bytes) : Option (Parsed Nat) :=
  (readBytes 2 bs).map fun p => ⟨leVal p.val, p.used, p.rest⟩

def readU32LE (bs : Bytes) : Option (Parsed Nat) :=
  (readBytes 4 bs).map fun p => ⟨leVal p.val, p.used, p.rest⟩

/-! ## Byte writer -/

def u8Byte (n : Nat) : UInt8 := UInt8.ofNat n

def encU16LE (n : Nat) : Bytes := [u8Byte (n % 256), u8Byte (n / 256 % 256)]

def encU32LE (n : Nat) : Bytes :=
  [u8Byte (n % 256), u8Byte (n / 256 % 256), u8Byte (n / 65536 % 256), u8Byte (n / 16777216 % 256)]

/-! ## Reader lemmas -/

theorem readBytes_append (n : Nat) (xs rest : Bytes) (h : xs.length = n) :
    readBytes n (xs ++ rest) = some ⟨xs, n, rest⟩ := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons b t => simp at h
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons b t =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, readBytes, ih t h]

theorem readBytes_length (n : Nat) (bs : Bytes) (p : Parsed Bytes)
    (h : readBytes n bs = some p) : p.val.length = n ∧ p.used = n := by
  induction n generalizing bs p with
  | zero =>
    simp only [readBytes, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases bs with
    | nil => simp [readBytes] at h
    | cons b rest =>
      simp only [readBytes] at h
      cases hr : readBytes n rest with
      | none => simp [hr] at h
      | some q =>
        simp [hr] at h
        subst h
        obtain ⟨h1, h2⟩ := ih rest q hr
        simp [h1, h2]

theorem readBytes_split (n : Nat) (bs : Bytes) (p : Parsed Bytes)
    (h : readBytes n bs = some p) : bs = p.val ++ p.rest := by
  induction n generalizing bs p with
  | zero =>
    simp only [readBytes, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    cases bs with
    | nil => simp [readBytes] at h
    | cons b rest =>
      simp only [readBytes] at h
      cases hr : readBytes n rest with
      | none => simp [hr] at h
      | some q =>
        simp [hr] at h
        subst h
        simp [ih rest q hr]

/-! ## Little-endian round trips -/

theorem u8_toNat_ofNat_of_lt (n : Nat) (h : n < 256) : (u8Byte n).toNat = n := by
  simp [u8Byte, Nat.mod_eq_of_lt h]

theorem leVal_encU16LE (n : Nat) (h : n < 65536) : leVal (encU16LE n) = n := by
  simp only [encU16LE, leVal]
  rw [u8_toNat_ofNat_of_lt _ (Nat.mod_lt _ (by decide)),
      u8_toNat_ofNat_of_lt _ (Nat.mod_lt _ (by decide))]
  omega

theorem leVal_encU32LE (n : Nat) (h : n < 4294967296) : leVal (encU32LE n) = n := by
  simp only [encU32LE, leVal]
  rw [u8_toNat_ofNat_of_lt _ (Nat.mod_lt _ (by decide)),
      u8_toNat_ofNat_of_lt _ (Nat.mod_lt _ (by decide)),
      u8_toNat_ofNat_of_lt _ (Nat.mod_lt _ (by decide)),
      u8_toNat_ofNat_of_lt _ (Nat.mod_lt _ (by decide))]
  omega

theorem encU16LE_length (n : Nat) : (encU16LE n).length = 2 := rfl
theorem encU32LE_length (n : Nat) : (encU32LE n).length = 4 := rfl

theorem readU16LE_enc (n : Nat) (rest : Bytes) (h : n < 65536) :
    readU16LE (encU16LE n ++ rest) = some ⟨n, 2, rest⟩ := by
  simp only [readU16LE, readBytes_append 2 _ rest (encU16LE_length n), Option.map_some,
    leVal_encU16LE n h]

theorem readU32LE_enc (n : Nat) (rest : Bytes) (h : n < 4294967296) :
    readU32LE (encU32LE n ++ rest) = some ⟨n, 4, rest⟩ := by
  simp only [readU32LE, readBytes_append 4 _ rest (encU32LE_length n), Option.map_some,
    leVal_encU32LE n h]

/-! ## compact-u16 (short_vec), legacy / v0 only

  v1 and v2 do NOT use compact-u16: SIMD-0385 encodes NumInstructions,
  NumAddresses and the instruction header fields as fixed-width integers, and
  the signature count is the header field num_required_signatures. compact-u16
  is the legacy/v0 length prefix. It matters here because a transaction whose
  first byte has the high bit clear is legacy/v0, and because the task asks
  for malformed-varint vectors.

  Rules from solana-short-vec 3.3.0 (`visit_byte`):
  * 1 to 3 bytes, 7 payload bits each, high bit = continuation.
  * a continuation byte after the first that is 0x00 is an alias (non-minimal).
  * a continuation bit on the third byte is rejected.
  * the decoded value must fit in u16.
-/

inductive CompactError where
  | truncated
  | alias
  | overflow
  | byteThreeContinues
  deriving Repr, DecidableEq, BEq

def CompactError.name : CompactError → String
  | .truncated => "truncated"
  | .alias => "alias"
  | .overflow => "overflow"
  | .byteThreeContinues => "byteThreeContinues"

/-- Continuation bit set, for a byte value. Equivalent to `b &&& 0x80 != 0`. -/
def continues (b : Nat) : Bool := b / 128 % 2 == 1

theorem continues_of_lt (b : Nat) (h : b < 128) : continues b = false := by
  simp [continues, Nat.div_eq_of_lt h]

theorem continues_add128 (b : Nat) (h : b < 128) : continues (b + 128) = true := by
  have : (b + 128) / 128 = 1 := by omega
  simp [continues, this]

theorem mod128_add128 (b : Nat) (h : b < 128) : (b + 128) % 128 = b := by omega

def compactStep (nth : Nat) (b : UInt8) (acc : Nat) : Except CompactError (Option Nat) :=
  if b == 0 && nth != 0 then .error .alias
  else if nth ≥ 3 then .error .overflow
  else if nth == 2 && continues b.toNat then .error .byteThreeContinues
  else
    let v := acc + (b.toNat % 128) * 128 ^ nth
    if v > 65535 then .error .overflow
    else if !continues b.toNat then .ok (some v)
    else .ok none

def decodeCompactAux : Nat → Nat → Bytes → Except CompactError (Parsed Nat)
  | _, _, [] => .error .truncated
  | nth, acc, b :: bs =>
    match compactStep nth b acc with
    | .error e => .error e
    | .ok (some v) => .ok ⟨v, nth + 1, bs⟩
    | .ok none => decodeCompactAux (nth + 1) (acc + (b.toNat % 128) * 128 ^ nth) bs

def decodeCompact (bs : Bytes) : Except CompactError (Parsed Nat) :=
  decodeCompactAux 0 0 bs

def encodeCompact (n : Nat) : Bytes :=
  if n < 128 then [u8Byte n]
  else if n < 16384 then [u8Byte (n % 128 + 128), u8Byte (n / 128)]
  else [u8Byte (n % 128 + 128), u8Byte (n / 128 % 128 + 128), u8Byte (n / 16384)]

theorem encodeCompact_length_le (n : Nat) : (encodeCompact n).length ≤ 3 := by
  unfold encodeCompact
  split
  · simp
  · split <;> simp

theorem compact_roundtrip_short (n : Nat) (rest : Bytes) (h : n < 128) :
    decodeCompact (encodeCompact n ++ rest) = .ok ⟨n, 1, rest⟩ := by
  have hb : (u8Byte n).toNat = n := u8_toNat_ofNat_of_lt n (by omega)
  have henc : encodeCompact n = [u8Byte n] := by simp [encodeCompact, h]
  simp [henc, decodeCompact, decodeCompactAux, compactStep, hb, continues_of_lt n h,
    Nat.mod_eq_of_lt h]
  rw [ite_eq_right (show ¬ 65535 < n by omega)]

theorem compact_roundtrip_mid (n : Nat) (rest : Bytes) (h1 : 128 ≤ n) (h2 : n < 16384) :
    decodeCompact (encodeCompact n ++ rest) = .ok ⟨n, 2, rest⟩ := by
  have henc : encodeCompact n = [u8Byte (n % 128 + 128), u8Byte (n / 128)] := by
    simp [encodeCompact, show ¬ n < 128 by omega, h2]
  have b0 : (u8Byte (n % 128 + 128)).toNat = n % 128 + 128 :=
    u8_toNat_ofNat_of_lt _ (by omega)
  have b1 : (u8Byte (n / 128)).toNat = n / 128 := u8_toNat_ofNat_of_lt _ (by omega)
  have hq : n / 128 < 128 := by omega
  have hm : n % 128 < 128 := Nat.mod_lt _ (by decide)
  have hnz : (u8Byte (n / 128) == 0) = false := by
    simp
    intro hz
    have := congrArg UInt8.toNat hz
    rw [b1] at this
    simp at this
    omega
  simp [henc, decodeCompact, decodeCompactAux, compactStep, b0, b1, hnz,
    continues_add128 _ hm, mod128_add128 _ hm, continues_of_lt _ hq, Nat.mod_eq_of_lt hq]
  rw [ite_eq_right (show ¬ 65535 < n % 128 by omega)]
  simp only
  rw [ite_eq_right (show ¬ 65535 < n % 128 + n / 128 * 128 by omega)]
  simp only [Except.ok.injEq, Parsed.mk.injEq, and_true]
  omega

theorem compact_roundtrip_long (n : Nat) (rest : Bytes) (h1 : 16384 ≤ n) (h2 : n < 65536) :
    decodeCompact (encodeCompact n ++ rest) = .ok ⟨n, 3, rest⟩ := by
  have henc : encodeCompact n =
      [u8Byte (n % 128 + 128), u8Byte (n / 128 % 128 + 128), u8Byte (n / 16384)] := by
    simp [encodeCompact, show ¬ n < 128 by omega, show ¬ n < 16384 by omega]
  have b0 : (u8Byte (n % 128 + 128)).toNat = n % 128 + 128 :=
    u8_toNat_ofNat_of_lt _ (by omega)
  have b1 : (u8Byte (n / 128 % 128 + 128)).toNat = n / 128 % 128 + 128 :=
    u8_toNat_ofNat_of_lt _ (by omega)
  have b2 : (u8Byte (n / 16384)).toNat = n / 16384 := u8_toNat_ofNat_of_lt _ (by omega)
  have hm : n % 128 < 128 := Nat.mod_lt _ (by decide)
  have hm2 : n / 128 % 128 < 128 := Nat.mod_lt _ (by decide)
  have ht : n / 16384 < 128 := by omega
  have hnz1 : (u8Byte (n / 128 % 128 + 128) == 0) = false := by
    simp
    intro hz
    have := congrArg UInt8.toNat hz
    rw [b1] at this
    simp at this
  have hnz2 : (u8Byte (n / 16384) == 0) = false := by
    simp
    intro hz
    have := congrArg UInt8.toNat hz
    rw [b2] at this
    simp at this
    omega
  have hpow : (128 : Nat) ^ 2 = 16384 := by decide
  simp [henc, decodeCompact, decodeCompactAux, compactStep, b0, b1, b2, hnz1, hnz2,
    continues_add128 _ hm, mod128_add128 _ hm, continues_add128 _ hm2, mod128_add128 _ hm2,
    continues_of_lt _ ht, Nat.mod_eq_of_lt ht, hpow]
  rw [ite_eq_right (show ¬ 65535 < n % 128 by omega)]
  simp only
  rw [ite_eq_right (show ¬ 65535 < n % 128 + n / 128 % 128 * 128 by omega)]
  simp only
  rw [ite_eq_right (show ¬ 65535 < n % 128 + n / 128 % 128 * 128 + n / 16384 * 16384 by omega)]
  simp only [Except.ok.injEq, Parsed.mk.injEq, and_true]
  omega

/-- Decoding the canonical compact-u16 encoding of any u16 recovers the value
    and consumes exactly the encoded bytes. -/
theorem compact_roundtrip (n : Nat) (rest : Bytes) (h : n < 65536) :
    decodeCompact (encodeCompact n ++ rest) =
      .ok ⟨n, (encodeCompact n).length, rest⟩ := by
  by_cases h1 : n < 128
  · rw [compact_roundtrip_short n rest h1]
    simp [encodeCompact, h1]
  · by_cases h2 : n < 16384
    · rw [compact_roundtrip_mid n rest (by omega) h2]
      simp [encodeCompact, h1, h2]
    · rw [compact_roundtrip_long n rest (by omega) h]
      simp [encodeCompact, h1, h2]

/-! ## Signature schemes (SIMD-0759) -/

inductive Scheme where
  | ed25519
  | mldsa44
  deriving Repr, DecidableEq, BEq

def Scheme.id : Scheme → UInt8
  | .ed25519 => 0x00
  | .mldsa44 => 0x01

def schemeOfByte (b : UInt8) : Option Scheme :=
  if b == 0x00 then some .ed25519
  else if b == 0x01 then some .mldsa44
  else none

/-- Inline bump length. -/
def Scheme.bumpLen : Scheme → Nat
  | .ed25519 => 0
  | .mldsa44 => mldsa44BumpLen

/-- Inline public key length. -/
def Scheme.pkLen : Scheme → Nat
  | .ed25519 => 0
  | .mldsa44 => mldsa44PkLen

/-- Raw signature length (the only part SIMD-0759 entry hashing commits to). -/
def Scheme.sigLen : Scheme → Nat
  | .ed25519 => ed25519SigLen
  | .mldsa44 => mldsa44SigLen

/-- Serialized typed signature length: scheme || bump || public_key || signature. -/
def Scheme.typedLen (s : Scheme) : Nat := 1 + s.bumpLen + s.pkLen + s.sigLen

theorem ed25519_typed_len : Scheme.ed25519.typedLen = 65 := by decide
theorem mldsa44_typed_len : Scheme.mldsa44.typedLen = 3734 := by decide

theorem schemeOfByte_id (s : Scheme) : schemeOfByte s.id = some s := by
  cases s <;> decide

/-- A typed signature as carried in v2. For Ed25519, `bump` and `publicKey` are empty. -/
structure TypedSig where
  scheme : Scheme
  bump : Bytes
  publicKey : Bytes
  signature : Bytes
  deriving Repr, DecidableEq

def TypedSig.WF (s : TypedSig) : Prop :=
  s.bump.length = s.scheme.bumpLen ∧
  s.publicKey.length = s.scheme.pkLen ∧
  s.signature.length = s.scheme.sigLen

instance (s : TypedSig) : Decidable s.WF := by
  unfold TypedSig.WF; infer_instance

def encodeTypedSig (s : TypedSig) : Bytes :=
  s.scheme.id :: (s.bump ++ s.publicKey ++ s.signature)

theorem encodeTypedSig_length (s : TypedSig) (h : s.WF) :
    (encodeTypedSig s).length = s.scheme.typedLen := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [encodeTypedSig, Scheme.typedLen, h1, h2, h3]
  omega

/-- Parse one typed signature. Unknown scheme bytes are rejected
    (SIMD-0759: "Any typed signature's `scheme` is unknown or not active"). -/
def decodeTypedSig (bs : Bytes) : Option (Parsed TypedSig) :=
  match readByte bs with
  | none => none
  | some pb =>
    match schemeOfByte pb.val with
    | none => none
    | some sch =>
      match readBytes sch.bumpLen pb.rest with
      | none => none
      | some pbump =>
        match readBytes sch.pkLen pbump.rest with
        | none => none
        | some ppk =>
          match readBytes sch.sigLen ppk.rest with
          | none => none
          | some psig =>
            some ⟨⟨sch, pbump.val, ppk.val, psig.val⟩,
              1 + pbump.used + ppk.used + psig.used, psig.rest⟩

theorem decodeTypedSig_encode (s : TypedSig) (rest : Bytes) (h : s.WF) :
    decodeTypedSig (encodeTypedSig s ++ rest) =
      some ⟨s, (encodeTypedSig s).length, rest⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨sch, bump, pk, sig⟩ := s
  simp only at h1 h2 h3
  simp only [encodeTypedSig, List.cons_append, List.append_assoc, readByte, decodeTypedSig,
    schemeOfByte_id]
  rw [readBytes_append _ bump _ h1]
  simp only [readBytes_append _ pk _ h2, readBytes_append _ sig _ h3, List.length_cons,
    List.length_append]
  congr 1
  simp only [Parsed.mk.injEq, true_and, and_true]
  omega

def decodeN {α : Type} (dec : Bytes → Option (Parsed α)) : Nat → Bytes → Option (Parsed (List α))
  | 0, bs => some ⟨[], 0, bs⟩
  | n + 1, bs =>
    match dec bs with
    | none => none
    | some p =>
      match decodeN dec n p.rest with
      | none => none
      | some q => some ⟨p.val :: q.val, p.used + q.used, q.rest⟩

/-- v1 signatures are bare 64-byte Ed25519 signatures (SIMD-0385). -/
def decodeV1Sig (bs : Bytes) : Option (Parsed Bytes) := readBytes ed25519SigLen bs

theorem decodeV1Sig_encode (s rest : Bytes) (h : s.length = ed25519SigLen) :
    decodeV1Sig (s ++ rest) = some ⟨s, ed25519SigLen, rest⟩ :=
  readBytes_append _ s rest h

theorem decodeN_encode {α : Type} (dec : Bytes → Option (Parsed α)) (enc : α → Bytes)
    (hdec : ∀ a rest, dec (enc a ++ rest) = some ⟨a, (enc a).length, rest⟩)
    (xs : List α) (rest : Bytes) :
    decodeN dec xs.length ((xs.map enc).flatten ++ rest) =
      some ⟨xs, ((xs.map enc).flatten).length, rest⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.length_cons, decodeN,
      hdec x, ih]
    simp [List.length_append]

/-! ## v1 / v2 message (SIMD-0385 layout, shared by SIMD-0759) -/

structure InstrHeader where
  programIndex : Nat
  numAccounts : Nat
  dataLen : Nat
  deriving Repr, DecidableEq

structure Instruction where
  header : InstrHeader
  accounts : Bytes
  data : Bytes
  deriving Repr, DecidableEq

structure Message where
  version : UInt8
  numRequiredSignatures : Nat
  numReadonlySigned : Nat
  numReadonlyUnsigned : Nat
  configMask : Nat
  lifetime : Bytes
  numInstructions : Nat
  numAddresses : Nat
  addresses : List Bytes
  configValues : List Bytes
  instructions : List Instruction
  deriving Repr, DecidableEq

inductive Format where
  | v1
  | v2
  deriving Repr, DecidableEq, BEq

def Format.versionByte : Format → UInt8
  | .v1 => v1VersionByte
  | .v2 => v2VersionByte

structure Transaction where
  format : Format
  message : Message
  /-- v1: bare 64-byte Ed25519 signatures. -/
  v1Signatures : List Bytes
  /-- v2: typed signatures. -/
  v2Signatures : List TypedSig
  deriving Repr, DecidableEq

/-- Number of set bits in the low 32 bits. Each set bit is one 4-byte config slot
    (SIMD-0385 TransactionConfigMask). -/
def popcount32 (m : Nat) : Nat :=
  ((List.range 32).map fun i => m / 2 ^ i % 2).sum

def bitSet (m i : Nat) : Bool := m / 2 ^ i % 2 == 1

/-- Mask validity. Bits 0 and 1 encode one 8-byte priority fee and must be both
    set or both clear (SIMD-0385). Reserved bits above bit 4 are rejected by
    agave-transaction-view `sanitize_mask` (allowed mask 0b1_1111); the SIMD text
    does not state that rule explicitly, so it is labelled an implementation rule. -/
def configMaskValid (m : Nat) : Bool :=
  m < 32 && (bitSet m 0 == bitSet m 1)

def encodeInstrHeader (h : InstrHeader) : Bytes :=
  u8Byte h.programIndex :: u8Byte h.numAccounts :: encU16LE h.dataLen

def decodeInstrHeader (bs : Bytes) : Option (Parsed InstrHeader) :=
  match readByte bs with
  | none => none
  | some p1 =>
    match readByte p1.rest with
    | none => none
    | some p2 =>
      match readU16LE p2.rest with
      | none => none
      | some p3 => some ⟨⟨p1.val.toNat, p2.val.toNat, p3.val⟩, 1 + 1 + p3.used, p3.rest⟩

def InstrHeader.WF (h : InstrHeader) : Prop :=
  h.programIndex < 256 ∧ h.numAccounts < 256 ∧ h.dataLen < 65536

theorem decodeInstrHeader_encode (h : InstrHeader) (rest : Bytes) (hw : h.WF) :
    decodeInstrHeader (encodeInstrHeader h ++ rest) = some ⟨h, 4, rest⟩ := by
  obtain ⟨hp, hn, hd⟩ := hw
  obtain ⟨p, n, d⟩ := h
  simp only at hp hn hd
  simp [encodeInstrHeader, decodeInstrHeader, readByte,
    readU16LE_enc d rest hd, u8_toNat_ofNat_of_lt p hp, u8_toNat_ofNat_of_lt n hn]

def encodeInstructionPayload (ix : Instruction) : Bytes := ix.accounts ++ ix.data

def decodeInstructionPayload (h : InstrHeader) (bs : Bytes) : Option (Parsed Instruction) :=
  match readBytes h.numAccounts bs with
  | none => none
  | some pa =>
    match readBytes h.dataLen pa.rest with
    | none => none
    | some pd => some ⟨⟨h, pa.val, pd.val⟩, pa.used + pd.used, pd.rest⟩

/-! ### Message serializer -/

def encodeMessage (m : Message) : Bytes :=
  m.version ::
  u8Byte m.numRequiredSignatures ::
  u8Byte m.numReadonlySigned ::
  u8Byte m.numReadonlyUnsigned ::
  (encU32LE m.configMask ++
  (m.lifetime ++
  (u8Byte m.numInstructions ::
  u8Byte m.numAddresses ::
  (m.addresses.flatten ++
  (m.configValues.flatten ++
  ((m.instructions.map (fun ix => encodeInstrHeader ix.header)).flatten ++
   (m.instructions.map encodeInstructionPayload).flatten))))))

/-! ### Message parser -/

def decodeHeaders : Nat → Bytes → Option (Parsed (List InstrHeader)) :=
  decodeN decodeInstrHeader

def decodePayloads : List InstrHeader → Bytes → Option (Parsed (List Instruction))
  | [], bs => some ⟨[], 0, bs⟩
  | h :: hs, bs =>
    match decodeInstructionPayload h bs with
    | none => none
    | some p =>
      match decodePayloads hs p.rest with
      | none => none
      | some q => some ⟨p.val :: q.val, p.used + q.used, q.rest⟩

/-- Parse a v1 or v2 message from the front of the buffer. The message ends
    where the instruction payloads end; signatures follow. -/
def decodeMessage (bs : Bytes) : Option (Parsed Message) := do
  let pv ← readByte bs
  if !(pv.val == v1VersionByte || pv.val == v2VersionByte) then none else
  let pReq ← readByte pv.rest
  let pRoS ← readByte pReq.rest
  let pRoU ← readByte pRoS.rest
  let pMask ← readU32LE pRoU.rest
  let pLife ← readBytes 32 pMask.rest
  let pNi ← readByte pLife.rest
  let pNa ← readByte pNi.rest
  let pAddr ← decodeN (readBytes 32) pNa.val.toNat pNa.rest
  let pCfg ← decodeN (readBytes 4) (popcount32 pMask.val) pAddr.rest
  let pHdr ← decodeHeaders pNi.val.toNat pCfg.rest
  let pIx ← decodePayloads pHdr.val pHdr.rest
  some ⟨{
    version := pv.val
    numRequiredSignatures := pReq.val.toNat
    numReadonlySigned := pRoS.val.toNat
    numReadonlyUnsigned := pRoU.val.toNat
    configMask := pMask.val
    lifetime := pLife.val
    numInstructions := pNi.val.toNat
    numAddresses := pNa.val.toNat
    addresses := pAddr.val
    configValues := pCfg.val
    instructions := pIx.val
  }, 42 + pAddr.used + pCfg.used + pHdr.used + pIx.used, pIx.rest⟩

/-! ### Transaction parser -/

inductive ParseError where
  | empty
  | legacyOrV0
  | unknownVersion (b : UInt8)
  | truncatedMessage
  | truncatedSignatures
  | unknownScheme (b : UInt8)
  | trailingBytes (n : Nat)
  deriving Repr, DecidableEq, BEq

def ParseError.name : ParseError → String
  | .empty => "empty"
  | .legacyOrV0 => "legacyOrV0"
  | .unknownVersion _ => "unknownVersion"
  | .truncatedMessage => "truncatedMessage"
  | .truncatedSignatures => "truncatedSignatures"
  | .unknownScheme _ => "unknownScheme"
  | .trailingBytes _ => "trailingBytes"

/-- Scan typed signatures, reporting an unknown scheme byte precisely. -/
def scanTyped : Nat → Bytes → Except ParseError (List TypedSig × Bytes)
  | 0, bs => .ok ([], bs)
  | n + 1, bs =>
    match bs with
    | [] => .error .truncatedSignatures
    | b :: _ =>
      match schemeOfByte b with
      | none => .error (.unknownScheme b)
      | some _ =>
        match decodeTypedSig bs with
        | none => .error .truncatedSignatures
        | some p =>
          match scanTyped n p.rest with
          | .error e => .error e
          | .ok (ss, rest) => .ok (p.val :: ss, rest)

/-- Parse a complete v1 or v2 transaction. Rejects trailing bytes
    (SIMD-0385: "must not contain trailing data"; SIMD-0759: typed signatures
    must end exactly at the end of the transaction). -/
def decodeTransaction (bs : Bytes) : Except ParseError Transaction :=
  match bs with
  | [] => .error .empty
  | b :: _ =>
    if b.toNat / 128 % 2 == 0 then .error .legacyOrV0
    else if !(b == v1VersionByte || b == v2VersionByte) then .error (.unknownVersion b)
    else
      match decodeMessage bs with
      | none => .error .truncatedMessage
      | some pm =>
        let n := pm.val.numRequiredSignatures
        if b == v1VersionByte then
          match decodeN decodeV1Sig n pm.rest with
          | none => .error .truncatedSignatures
          | some ps =>
            if ps.rest.isEmpty then
              .ok { format := .v1, message := pm.val, v1Signatures := ps.val, v2Signatures := [] }
            else .error (.trailingBytes ps.rest.length)
        else
          match scanTyped n pm.rest with
          | .error e => .error e
          | .ok (ss, rest) =>
            if rest.isEmpty then
              .ok { format := .v2, message := pm.val, v1Signatures := [], v2Signatures := ss }
            else .error (.trailingBytes rest.length)

def encodeSignatures (tx : Transaction) : Bytes :=
  match tx.format with
  | .v1 => tx.v1Signatures.flatten
  | .v2 => (tx.v2Signatures.map encodeTypedSig).flatten

/-- Serialize a transaction: message, then signatures (v1) or typed signatures (v2). -/
def encodeTransaction (tx : Transaction) : Bytes :=
  encodeMessage tx.message ++ encodeSignatures tx

/-- The signed message is the portion of the transaction before the signatures
    (SIMD-0385 "Signatures", SIMD-0759 "Signature verification"). -/
def messageBytes (tx : Transaction) : Bytes := encodeMessage tx.message

/-! ## Structural sanitization (SIMD-0385 header rules, shared by v2) -/

inductive SanitizeError where
  | versionMismatch
  | zeroRequiredSignatures
  | feePayerReadonly
  | addressCountTooSmall
  | tooManySignatures
  | tooManyInstructions
  | signatureCountMismatch
  | addressLength
  | lifetimeLength
  | configValueLength
  | configMaskInvalid
  | instructionCountMismatch
  | addressListCountMismatch
  | instructionPayloadMismatch
  | duplicateAddress
  | instructionAccountIndexOutOfRange
  | programIndexOutOfRange
  | typedSignatureShape
  | v1SignatureLength
  | fieldOverflow
  | heapSizeInvalid
  deriving Repr, DecidableEq, BEq

def SanitizeError.name : SanitizeError → String
  | .versionMismatch => "versionMismatch"
  | .zeroRequiredSignatures => "zeroRequiredSignatures"
  | .feePayerReadonly => "feePayerReadonly"
  | .addressCountTooSmall => "addressCountTooSmall"
  | .tooManySignatures => "tooManySignatures"
  | .tooManyInstructions => "tooManyInstructions"
  | .signatureCountMismatch => "signatureCountMismatch"
  | .addressLength => "addressLength"
  | .lifetimeLength => "lifetimeLength"
  | .configValueLength => "configValueLength"
  | .configMaskInvalid => "configMaskInvalid"
  | .instructionCountMismatch => "instructionCountMismatch"
  | .addressListCountMismatch => "addressListCountMismatch"
  | .instructionPayloadMismatch => "instructionPayloadMismatch"
  | .duplicateAddress => "duplicateAddress"
  | .instructionAccountIndexOutOfRange => "instructionAccountIndexOutOfRange"
  | .programIndexOutOfRange => "programIndexOutOfRange"
  | .typedSignatureShape => "typedSignatureShape"
  | .v1SignatureLength => "v1SignatureLength"
  | .fieldOverflow => "fieldOverflow"
  | .heapSizeInvalid => "heapSizeInvalid"

def hasDup : List Bytes → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/-- Requested heap size (SIMD-0385 config bit 4). When bit 4 is set, the value in
    its 4-byte little-endian config slot must be a multiple of 1 KiB in the
    inclusive range [32 KiB, 256 KiB]; otherwise sanitization fails. Config slots
    follow set mask bits in bit order, so the heap slot is preceded by one slot
    per set bit among bits 0..3. When bit 4 is clear the heap size is 32 KiB. -/
def heapSizeValid (m : Message) : Bool :=
  if bitSet m.configMask 4 then
    match m.configValues[popcount32 (m.configMask % 16)]? with
    | some slot =>
      let v := leVal slot
      decide (32768 ≤ v ∧ v ≤ 262144 ∧ v % 1024 = 0)
    | none => false
  else true

/-- Structural checks that do not depend on feature-gated limits, other than the
    SIMD-0385 signature (12) and instruction (64) caps. The account-lock limit
    (64, later 96 / 128 under SIMD-0596 / SIMD-0743) is intentionally not
    enforced here; SIMD-0791 says it is enforced independently of size. -/
def sanitize (tx : Transaction) : Except SanitizeError Unit := do
  let m := tx.message
  if m.version != tx.format.versionByte then throw .versionMismatch
  if m.numRequiredSignatures ≥ 256 || m.numReadonlySigned ≥ 256 ||
     m.numReadonlyUnsigned ≥ 256 || m.numInstructions ≥ 256 || m.numAddresses ≥ 256 ||
     m.configMask ≥ 4294967296 then throw .fieldOverflow
  if m.lifetime.length != 32 then throw .lifetimeLength
  if m.addresses.length != m.numAddresses then throw .addressListCountMismatch
  if !(m.addresses.all (fun a => a.length == 32)) then throw .addressLength
  if m.configValues.length != popcount32 m.configMask then throw .configValueLength
  if !(m.configValues.all (fun c => c.length == 4)) then throw .configValueLength
  if !configMaskValid m.configMask then throw .configMaskInvalid
  if !heapSizeValid m then throw .heapSizeInvalid
  if m.instructions.length != m.numInstructions then throw .instructionCountMismatch
  if m.numRequiredSignatures == 0 then throw .zeroRequiredSignatures
  if m.numReadonlySigned ≥ m.numRequiredSignatures then throw .feePayerReadonly
  if m.numAddresses < m.numRequiredSignatures + m.numReadonlyUnsigned then
    throw .addressCountTooSmall
  if m.numRequiredSignatures > maxSignatures then throw .tooManySignatures
  if m.numInstructions > maxInstructions then throw .tooManyInstructions
  if hasDup m.addresses then throw .duplicateAddress
  if !(m.instructions.all (fun ix =>
      ix.accounts.length == ix.header.numAccounts && ix.data.length == ix.header.dataLen)) then
    throw .instructionPayloadMismatch
  if !(m.instructions.all (fun ix => ix.header.programIndex < m.numAddresses)) then
    throw .programIndexOutOfRange
  if !(m.instructions.all (fun ix => ix.accounts.all (fun b => b.toNat < m.numAddresses))) then
    throw .instructionAccountIndexOutOfRange
  match tx.format with
  | .v1 =>
    if tx.v1Signatures.length != m.numRequiredSignatures then throw .signatureCountMismatch
    if !(tx.v1Signatures.all (fun s => s.length == ed25519SigLen)) then throw .v1SignatureLength
    if !tx.v2Signatures.isEmpty then throw .signatureCountMismatch
  | .v2 =>
    if tx.v2Signatures.length != m.numRequiredSignatures then throw .signatureCountMismatch
    if !(tx.v2Signatures.all (fun s => decide s.WF)) then throw .typedSignatureShape
    if !tx.v1Signatures.isEmpty then throw .signatureCountMismatch

def isSanitized (tx : Transaction) : Bool :=
  match sanitize tx with
  | .ok _ => true
  | .error _ => false

/-! ## Round-trip: decode ∘ encode = id for well-formed v1 / v2 transactions -/

def Instruction.WF (ix : Instruction) : Prop :=
  ix.header.WF ∧ ix.accounts.length = ix.header.numAccounts ∧
  ix.data.length = ix.header.dataLen

/-- Structural well-formedness needed for the wire codec to be invertible. -/
def Message.WF (m : Message) : Prop :=
  (m.version = v1VersionByte ∨ m.version = v2VersionByte) ∧
  m.numRequiredSignatures < 256 ∧ m.numReadonlySigned < 256 ∧
  m.numReadonlyUnsigned < 256 ∧ m.configMask < 4294967296 ∧
  m.lifetime.length = 32 ∧
  m.numInstructions < 256 ∧ m.numAddresses < 256 ∧
  m.addresses.length = m.numAddresses ∧ (∀ a ∈ m.addresses, a.length = 32) ∧
  m.configValues.length = popcount32 m.configMask ∧ (∀ c ∈ m.configValues, c.length = 4) ∧
  m.instructions.length = m.numInstructions ∧ (∀ ix ∈ m.instructions, ix.WF)

def Transaction.WF (tx : Transaction) : Prop :=
  tx.message.WF ∧ tx.message.version = tx.format.versionByte ∧
  match tx.format with
  | .v1 => tx.v1Signatures.length = tx.message.numRequiredSignatures ∧
      (∀ s ∈ tx.v1Signatures, s.length = ed25519SigLen) ∧ tx.v2Signatures = []
  | .v2 => tx.v2Signatures.length = tx.message.numRequiredSignatures ∧
      (∀ s ∈ tx.v2Signatures, s.WF) ∧ tx.v1Signatures = []

theorem decodeN_fixed (k : Nat) (xs : List Bytes) (rest : Bytes)
    (h : ∀ a ∈ xs, a.length = k) :
    decodeN (readBytes k) xs.length (xs.flatten ++ rest) =
      some ⟨xs, (xs.flatten).length, rest⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.length = k := h x (by simp)
    have hxs : ∀ a ∈ xs, a.length = k := fun a ha => h a (by simp [ha])
    simp only [List.flatten_cons, List.length_cons, List.append_assoc, decodeN,
      readBytes_append k x _ hx, ih hxs, List.length_append, hx]

theorem decodePayloads_encode (ixs : List Instruction) (rest : Bytes)
    (h : ∀ ix ∈ ixs, ix.WF) :
    decodePayloads (ixs.map Instruction.header)
      ((ixs.map encodeInstructionPayload).flatten ++ rest) =
      some ⟨ixs, ((ixs.map encodeInstructionPayload).flatten).length, rest⟩ := by
  induction ixs with
  | nil => rfl
  | cons ix ixs ih =>
    obtain ⟨hh, ha, hd⟩ := h ix (by simp)
    have hrest : ∀ j ∈ ixs, j.WF := fun j hj => h j (by simp [hj])
    simp only [List.map_cons, List.flatten_cons, encodeInstructionPayload, List.append_assoc,
      decodePayloads, decodeInstructionPayload, readBytes_append _ ix.accounts _ ha]
    simp only [readBytes_append _ ix.data _ hd]
    simp only [ih hrest, List.length_append, ha, hd, Nat.add_assoc]


theorem flatten_headers_length (ixs : List Instruction) (h : ∀ ix ∈ ixs, ix.WF) :
    ((ixs.map (fun ix => encodeInstrHeader ix.header)).flatten).length = 4 * ixs.length := by
  induction ixs with
  | nil => simp
  | cons ix ixs ih =>
    have := ih (fun j hj => h j (by simp [hj]))
    have hl : (encodeInstrHeader ix.header).length = 4 := rfl
    simp only [List.map_cons, List.flatten_cons, List.length_append, hl, this,
      List.length_cons]
    omega

theorem decodeMessage_encode (m : Message) (rest : Bytes) (hw : m.WF) :
    decodeMessage (encodeMessage m ++ rest) = some ⟨m, (encodeMessage m).length, rest⟩ := by
  obtain ⟨hver, hreq, hros, hrou, hmask, hlife, hni, hna, haddrLen, haddr, hcfgLen, hcfg,
    hixLen, hix⟩ := hw
  have hv : (m.version == v1VersionByte || m.version == v2VersionByte) = true := by
    rcases hver with h | h <;> simp [h]
  have e1 := u8_toNat_ofNat_of_lt m.numRequiredSignatures hreq
  have e2 := u8_toNat_ofNat_of_lt m.numReadonlySigned hros
  have e3 := u8_toNat_ofNat_of_lt m.numReadonlyUnsigned hrou
  have e4 := u8_toNat_ofNat_of_lt m.numInstructions hni
  have e5 := u8_toNat_ofNat_of_lt m.numAddresses hna
  have hheads : decodeN decodeInstrHeader m.instructions.length
      ((m.instructions.map (fun ix => encodeInstrHeader ix.header)).flatten ++
        ((m.instructions.map encodeInstructionPayload).flatten ++ rest)) =
      some ⟨m.instructions.map Instruction.header,
        ((m.instructions.map (fun ix => encodeInstrHeader ix.header)).flatten).length,
        (m.instructions.map encodeInstructionPayload).flatten ++ rest⟩ := by
    have key : ∀ (ixs : List Instruction) (r : Bytes), (∀ ix ∈ ixs, ix.WF) →
        decodeN decodeInstrHeader ixs.length
          ((ixs.map (fun ix => encodeInstrHeader ix.header)).flatten ++ r) =
          some ⟨ixs.map Instruction.header,
            ((ixs.map (fun ix => encodeInstrHeader ix.header)).flatten).length, r⟩ := by
      intro ixs
      induction ixs with
      | nil => intro r _; rfl
      | cons ix ixs ih =>
        intro r hw
        have hx := (hw ix (by simp)).1
        have hrest : ∀ j ∈ ixs, j.WF := fun j hj => hw j (by simp [hj])
        simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc, decodeN,
          decodeInstrHeader_encode ix.header _ hx, ih r hrest, List.length_append]
        rfl
    exact key m.instructions _ hix
  simp only [encodeMessage, decodeMessage, List.cons_append, List.append_assoc, readByte,
    bind, Option.bind]
  rw [readU32LE_enc m.configMask _ hmask]
  simp only [readBytes_append 32 m.lifetime _ hlife, e4, e5]
  simp only [← haddrLen, decodeN_fixed 32 m.addresses _ haddr]
  simp only [← hcfgLen, decodeN_fixed 4 m.configValues _ hcfg]
  simp only [decodeHeaders]
  simp only [← hixLen, hheads]
  simp only [decodePayloads_encode m.instructions rest hix]
  have hnot : (!(m.version == v1VersionByte || m.version == v2VersionByte)) = false := by
    simp [hv]
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, e1, e2, e3]
  simp_all
  rw [encU32LE_length]
  omega

theorem scanTyped_encode (ss : List TypedSig) (rest : Bytes) (h : ∀ s ∈ ss, s.WF) :
    scanTyped ss.length ((ss.map encodeTypedSig).flatten ++ rest) = .ok (ss, rest) := by
  induction ss generalizing rest with
  | nil => rfl
  | cons s ss ih =>
    have hs := h s (by simp)
    have hss : ∀ t ∈ ss, t.WF := fun t ht => h t (by simp [ht])
    have hd := decodeTypedSig_encode s ((ss.map encodeTypedSig).flatten ++ rest) hs
    have hsch : schemeOfByte s.scheme.id = some s.scheme := schemeOfByte_id s.scheme
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc]
    simp only [encodeTypedSig, List.cons_append, List.append_assoc] at hd ⊢
    simp only [scanTyped, hsch, hd, ih rest hss]

theorem decodeN_v1_encode (ss : List Bytes) (rest : Bytes)
    (h : ∀ s ∈ ss, s.length = ed25519SigLen) :
    decodeN decodeV1Sig ss.length (ss.flatten ++ rest) = some ⟨ss, ss.flatten.length, rest⟩ :=
  decodeN_fixed ed25519SigLen ss rest h

theorem v1_high_bit : (v1VersionByte.toNat / 128 % 2 == 0) = false := by decide
theorem v2_high_bit : (v2VersionByte.toNat / 128 % 2 == 0) = false := by decide

/-- Round trip: decoding the serialization of a well-formed v1 or v2 transaction
    returns exactly that transaction. -/
theorem decode_encode_transaction (tx : Transaction) (hw : tx.WF) :
    decodeTransaction (encodeTransaction tx) = .ok tx := by
  obtain ⟨hm, hver, hsig⟩ := hw
  obtain ⟨fmt, m, v1s, v2s⟩ := tx
  have hmv : m.version = fmt.versionByte := hver
  cases fmt with
  | v1 =>
    simp only [Format.versionByte] at hmv
    obtain ⟨hlen, hall, hv2⟩ := hsig
    subst hv2
    have hmsg : decodeMessage (encodeMessage m ++ v1s.flatten) =
        some ⟨m, (encodeMessage m).length, v1s.flatten⟩ :=
      decodeMessage_encode m v1s.flatten hm
    simp only [encodeTransaction, encodeSignatures]
    conv => lhs; unfold decodeTransaction
    rw [show encodeMessage m ++ v1s.flatten = m.version ::
        (u8Byte m.numRequiredSignatures :: u8Byte m.numReadonlySigned ::
         u8Byte m.numReadonlyUnsigned :: (encU32LE m.configMask ++ (m.lifetime ++
         (u8Byte m.numInstructions :: u8Byte m.numAddresses :: (m.addresses.flatten ++
         (m.configValues.flatten ++
         ((m.instructions.map (fun ix => encodeInstrHeader ix.header)).flatten ++
          (m.instructions.map encodeInstructionPayload).flatten ++ v1s.flatten))))))) from by simp [encodeMessage, List.append_assoc]]
    simp only [hmv, Bool.false_eq_true, ↓reduceIte, v1VersionByte, v2VersionByte,
      beq_self_eq_true, Bool.true_or, Bool.not_true]
    have hfold : (129 ::
        (u8Byte m.numRequiredSignatures :: u8Byte m.numReadonlySigned ::
         u8Byte m.numReadonlyUnsigned :: (encU32LE m.configMask ++ (m.lifetime ++
         (u8Byte m.numInstructions :: u8Byte m.numAddresses :: (m.addresses.flatten ++
         (m.configValues.flatten ++
         ((m.instructions.map (fun ix => encodeInstrHeader ix.header)).flatten ++
          (m.instructions.map encodeInstructionPayload).flatten ++ v1s.flatten)))))))) =
        encodeMessage m ++ v1s.flatten := by
      simp [encodeMessage, hmv, List.append_assoc]
      rfl
    simp only [hfold, hmsg]
    have hlen' : v1s.length = m.numRequiredSignatures := hlen
    rw [← hlen', show v1s.flatten = v1s.flatten ++ [] from (List.append_nil _).symm,
      decodeN_v1_encode v1s [] hall]
    simp
  | v2 =>
    simp only [Format.versionByte] at hmv
    obtain ⟨hlen, hall, hv1⟩ := hsig
    subst hv1
    have hmsg : decodeMessage (encodeMessage m ++ (v2s.map encodeTypedSig).flatten) =
        some ⟨m, (encodeMessage m).length, (v2s.map encodeTypedSig).flatten⟩ :=
      decodeMessage_encode m _ hm
    simp only [encodeTransaction, encodeSignatures]
    conv => lhs; unfold decodeTransaction
    rw [show encodeMessage m ++ (v2s.map encodeTypedSig).flatten = m.version ::
        (u8Byte m.numRequiredSignatures :: u8Byte m.numReadonlySigned ::
         u8Byte m.numReadonlyUnsigned :: (encU32LE m.configMask ++ (m.lifetime ++
         (u8Byte m.numInstructions :: u8Byte m.numAddresses :: (m.addresses.flatten ++
         (m.configValues.flatten ++
         ((m.instructions.map (fun ix => encodeInstrHeader ix.header)).flatten ++
          (m.instructions.map encodeInstructionPayload).flatten ++
            (v2s.map encodeTypedSig).flatten))))))) from by simp [encodeMessage, List.append_assoc]]
    have hne : (v2VersionByte == v1VersionByte) = false := by decide
    simp only [hmv, Bool.false_eq_true, ↓reduceIte, v1VersionByte, v2VersionByte,
      beq_self_eq_true, Bool.or_true, Bool.not_true]
    have hfold : (130 ::
        (u8Byte m.numRequiredSignatures :: u8Byte m.numReadonlySigned ::
         u8Byte m.numReadonlyUnsigned :: (encU32LE m.configMask ++ (m.lifetime ++
         (u8Byte m.numInstructions :: u8Byte m.numAddresses :: (m.addresses.flatten ++
         (m.configValues.flatten ++
         ((m.instructions.map (fun ix => encodeInstrHeader ix.header)).flatten ++
          (m.instructions.map encodeInstructionPayload).flatten ++
            (v2s.map encodeTypedSig).flatten)))))))) =
        encodeMessage m ++ (v2s.map encodeTypedSig).flatten := by
      simp [encodeMessage, hmv, List.append_assoc]
      rfl
    simp only [hfold, hmsg]
    have hlen' : v2s.length = m.numRequiredSignatures := hlen
    rw [← hlen', show (v2s.map encodeTypedSig).flatten = (v2s.map encodeTypedSig).flatten ++ [] from
      (List.append_nil _).symm, scanTyped_encode v2s [] hall]
    simp

end TxV2Lean
