import EvmYul.UInt256
import EvmYul.FFI.ffi
import EvmYul.SpongeHash.Keccak256
import EvmYul.MachineStateOps
import EvmYul.EVM.Proof.Memory

namespace EvmYul

namespace Specs

/-- Legacy backend labels. Both public Keccak entry points now use pure Lean. -/
inductive HashBackend where
  | PureKernel
  | RuntimeFFI
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Keccak-256 sponge rate in bytes (`1088 / 8 = 136`). -/
def rateBytes : ℕ := 136

/-- Keccak-256 digest size in bytes (`256 / 8 = 32`). -/
def digestBytes : ℕ := 32

/-- Keccak-f[1600] 24 round constants. -/
def roundConstants : List UInt64 :=
  EvmYul.SpongeHash.Keccak256.roundConstants

/-- 64-bit left circular rotation (`rotl64`). -/
def rotl64 (x : UInt64) (n : UInt64) : UInt64 :=
  EvmYul.SpongeHash.Keccak256.rotl64 x n

/-- 100% pure, kernel-reducible 25-lane Ethereum `Keccak-256` (`ByteArray → ByteArray`).
    Zero `@[extern]`, zero `@[implemented_by]`, zero axioms. -/
def pureKeccak256 (msg : ByteArray) : ByteArray :=
  EvmYul.SpongeHash.Keccak256.keccak256 msg

theorem pureKeccak256_size (msg : ByteArray) : (pureKeccak256 msg).size = 32 :=
  EvmYul.SpongeHash.Keccak256.keccak256_size msg

/-- Read the same zero-padded bytes as `MachineState.keccak256` for sizes below 2^64.
    A zero-length request does not access memory. -/
def extractKeccakMemorySlice (mem : ByteArray) (offset size : ℕ) : ByteArray :=
  if size = 0 then ByteArray.empty else mem.readWithPadding offset size

theorem extractKeccakMemorySlice_eq (mem : ByteArray) (offset size : ℕ) :
    extractKeccakMemorySlice mem offset size = mem.readWithPadding offset size := by
  by_cases h : size = 0
  · subst size
    have hzero : mem.readWithoutPadding offset 0 = ByteArray.empty := by
      unfold ByteArray.readWithoutPadding
      split <;> simp
    simp [extractKeccakMemorySlice, ByteArray.readWithPadding, hzero, ffi.ByteArray.zeroes]
    rfl
  · simp [extractKeccakMemorySlice, h]

#guard (extractKeccakMemorySlice ⟨#[7]⟩ 0 2).data == #[7, 0]
#guard (extractKeccakMemorySlice ⟨#[7]⟩ 2 2).data == #[0, 0]
#guard (extractKeccakMemorySlice ⟨#[7, 8]⟩ 1 1).data == #[8]

/-- Pure slice evaluation within the machine's `readWithPadding` size domain. -/
def evalKeccak256SliceWith (hashFn : ByteArray → ByteArray) (mem : ByteArray) (offset size : ℕ) : ByteArray :=
  hashFn (extractKeccakMemorySlice mem offset size)

/-- Pure kernel-reducible `KECCAK256` slice evaluation (`pureKeccak256`). -/
def keccak256MemorySlicePure (mem : ByteArray) (offset size : ℕ) : ByteArray :=
  evalKeccak256SliceWith pureKeccak256 mem offset size

theorem machine_keccak256_eq (state : MachineState) (offset size : UInt256) :
    (state.keccak256 offset size).1 = UInt256.ofNat (fromByteArrayBigEndian
      (keccak256MemorySlicePure state.memory offset.toNat size.toNat)) := by
  unfold keccak256MemorySlicePure evalKeccak256SliceWith
  rw [extractKeccakMemorySlice_eq]
  rfl

def paddedBytes (memory : ByteArray) (offset size : Nat) : ByteArray :=
  ⟨memory.data.extract offset (offset + size) ++
    Array.replicate (size - (memory.size - offset)) 0⟩

theorem read_paddedBytes (memory : ByteArray) (offset size : Nat)
    (hsize : size < 2 ^ 64) (hplatform : size < 2 ^ System.Platform.numBits) :
    memory.readWithPadding offset size = paddedBytes memory offset size := by
  have hread : memory.readWithoutPadding offset size = memory.extract offset (offset + size) := by
    unfold ByteArray.readWithoutPadding
    split
    · ext1
      rw [ByteArray.data_extract, Array.extract_eq_empty_of_le (by rw [ByteArray.size_data]; omega)]
      rfl
    · ext index <;> simp; omega
  unfold ByteArray.readWithPadding
  rw [ite_eq_right (by omega), hread]
  ext1
  simp only [ByteArray.data_append, ffi.ByteArray.zeroes, paddedBytes]
  have hlen : (memory.extract offset (offset + size)).size ≤ size := by simp; omega
  have hsmall := Nat.lt_of_le_of_lt hlen hplatform
  simp only [ByteArray.data_extract, USize.toNat, BitVec.natCast_eq_ofNat]
  rw [BitVec.toNat_sub_of_le]
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hplatform, Nat.mod_eq_of_lt hsmall]
    congr 2
    simp; omega
  · simpa only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hplatform,
      Nat.mod_eq_of_lt hsmall] using hlen

theorem machine_keccak256_result (state : MachineState) (offset size : UInt256)
    (hsize : size.toNat < 2 ^ 64) (hplatform : size.toNat < 2 ^ System.Platform.numBits) :
    state.keccak256 offset size =
      (UInt256.ofNat (fromByteArrayBigEndian
        (pureKeccak256 (paddedBytes state.memory offset.toNat size.toNat))),
       { state with activeWords := UInt256.ofNat (MachineState.M state.activeWords.toNat offset.toNat size.toNat) }) := by
  unfold MachineState.keccak256
  rw [read_paddedBytes _ _ _ hsize hplatform]
  rfl

/-- Legacy alias (`ffi.KEC` now equals `pureKeccak256`). -/
def keccak256MemorySliceFFI (mem : ByteArray) (offset size : ℕ) : ByteArray :=
  evalKeccak256SliceWith ffi.KEC mem offset size

/-- Theorem 1: For `size = 0`, `extractKeccakMemorySlice` always returns `ByteArray.empty`
    independently of `mem` and `offset`. -/
theorem extractKeccakMemorySlice_zero_size (mem : ByteArray) (offset : ℕ) :
    extractKeccakMemorySlice mem offset 0 = ByteArray.empty := by
  rfl

/-- Theorem 2: For `size = 0`, any hash backend `hashFn` evaluates `evalKeccak256SliceWith`
    to `hashFn ByteArray.empty` regardless of `mem` and `offset`. -/
theorem evalKeccak256SliceWith_zero_size (hashFn : ByteArray → ByteArray) (mem₁ mem₂ : ByteArray) (off₁ off₂ : ℕ) :
    evalKeccak256SliceWith hashFn mem₁ off₁ 0 = evalKeccak256SliceWith hashFn mem₂ off₂ 0 := by
  rfl

/-- Theorem 3: If a pure kernel hash function `pureHash` agrees with `ffi.KEC` on all `ByteArray` inputs,
    then their memory-slice `KECCAK256` evaluations are extensionally equal for all `(mem, offset, size)`. -/
theorem evalKeccak256SliceWith_backend_equiv
    (pureHash : ByteArray → ByteArray)
    (hAgree : ∀ msg : ByteArray, pureHash msg = ffi.KEC msg)
    (mem : ByteArray) (offset size : ℕ) :
    evalKeccak256SliceWith pureHash mem offset size = keccak256MemorySliceFFI mem offset size := by
  unfold keccak256MemorySliceFFI evalKeccak256SliceWith
  exact hAgree (extractKeccakMemorySlice mem offset size)

/-- Theorem 4: Keccak-f[1600] defines exactly 24 round constants. -/
theorem roundConstants_length : roundConstants.length = 24 := by
  rfl

/-- Theorem 5: Keccak-256 rate (`136` bytes = `1088` bits) plus capacity (`64` bytes = `512` bits)
    equals the 200-byte (`1600`-bit) state width. -/
theorem rate_plus_capacity_bytes : rateBytes + 2 * digestBytes = 200 := by
  rfl

/-- Theorem 6: `rotl64 x 0 = x` for every 64-bit lane word `x`. -/
theorem rotl64_zero (x : UInt64) : rotl64 x 0 = x := by
  rfl

/-! ### Ethereum `Keccak-256` Known-Answer Tests (Kernel-Verified) -/

set_option maxRecDepth 200000 in
/-- Empty message `""` -> `c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470`. -/
theorem pureKeccak256_empty_kat :
    (pureKeccak256 ByteArray.empty).data.toList =
      [0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c,
       0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0,
       0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b,
       0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70] := by
  rfl

set_option maxRecDepth 200000 in
/-- `"abc"` -> `4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45`. -/
theorem pureKeccak256_abc_kat :
    (pureKeccak256 "abc".toUTF8).data.toList =
      [0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f,
       0xc7, 0xd4, 0x7b, 0xa8, 0x26, 0xc8, 0xd6, 0x67,
       0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36,
       0xec, 0x44, 0xf5, 0x8f, 0xa1, 0x2d, 0x6c, 0x45] := by
  rfl

-- Exact 135-byte single-byte-pad message (`0x00 ^ 135`) exercises `0x81` padding (`0x01 ^^^ 0x80`).
#guard (pureKeccak256 ⟨Array.replicate 135 0⟩).data.toList ==
  [0x29, 0xe3, 0x70, 0x4f, 0xee, 0xca, 0x7f, 0xb9,
   0xba, 0x22, 0x9f, 0x0f, 0xa0, 0x4d, 0x9b, 0x36,
   0x44, 0x9c, 0xf3, 0xad, 0x6e, 0x1d, 0x85, 0xd9,
   0xcf, 0xff, 0x3a, 0x10, 0xdf, 0x9a, 0xbc, 0x3e]

-- Exact 136-byte rate-boundary message (`0x00 ^ 136`) exercises 2-block padding (`0x01..0x80` in block 2).
#guard (pureKeccak256 ⟨Array.replicate 136 0⟩).data.toList ==
  [0x3a, 0x59, 0x12, 0xa7, 0xc5, 0xfa, 0xa0, 0x6e,
   0xe4, 0xfe, 0x90, 0x62, 0x53, 0xe3, 0x39, 0x46,
   0x7a, 0x9c, 0xe8, 0x7d, 0x53, 0x3c, 0x65, 0xbe,
   0x3c, 0x15, 0xcb, 0x23, 0x1c, 0xdb, 0x25, 0xf9]

private def sequenceDigest (size : Nat) : Nat :=
  fromByteArrayBigEndian (pureKeccak256 ⟨((List.range size).map UInt8.ofNat).toArray⟩)

#guard sequenceDigest 64 == 0x002030bde3d4cf89919649775cd71875c4d0ab1708a380e03fefc3a28aa24831
#guard sequenceDigest 65 == 0x64578d7b8ae53c452c57b27375f3827854a7ead6448dc566d77a6673701f50d3
#guard sequenceDigest 135 == 0xcbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62
#guard sequenceDigest 136 == 0x7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e
#guard sequenceDigest 137 == 0xac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db
#guard sequenceDigest 272 == 0xfdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e

end Specs

end EvmYul
