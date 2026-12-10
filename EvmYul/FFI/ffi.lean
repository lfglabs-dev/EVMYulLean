/-!
# FFI and Pure Kernel-Reducible Keccak-256

`ffi.KEC` and `ffi.KECCAK256` are implemented by a 100% pure, kernel-reducible 25-lane
`Keccak-f[1600]` Ethereum `Keccak-256` sponge (`EvmYul.SpongeHash.Keccak256.keccak256`) with
zero `@[extern]` / `@[implemented_by]` overrides on the proof path and zero extra module imports
(keeping `evmyul_EvmYul_FFI_ffi.so` self-contained for `--load-dynlib` callers).
-/

namespace EvmYul.SpongeHash.Keccak256

/-- 25-lane 1600-bit Keccak state (`5 × 5` lanes of 64 bits, indexed by `x + 5 * y`). -/
abbrev KeccakState := Vector UInt64 25

/-- Keccak-256 4-lane 256-bit digest. -/
abbrev Digest256 := Vector UInt64 4

/-- Keccak-256 sponge rate in bytes (`1088 / 8 = 136`). -/
def rateBytes : Nat := 136

/-- Keccak-256 digest size in bytes (`256 / 8 = 32`). -/
def digestBytes : Nat := 32

/-- Ethereum Keccak-256 domain padding start byte (`0x01`, pre-FIPS-202). -/
def padFirst : UInt8 := 0x01

/-- Keccak multi-rate padding final bit (`0x80`). -/
def padLast : UInt8 := 0x80

/-- Keccak-f[1600] 24 round constants. -/
def roundConstants : List UInt64 :=
  [ 0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000
  , 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009
  , 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a
  , 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003
  , 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a
  , 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
  ]

/-- Rotation offset `ρ` for each lane `i = x + 5 * y`. -/
def keccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- Lane permutation `π`: target index where lane `i = x + 5 * y` lands. -/
def keccakPi (i : Nat) : Nat :=
  i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-- Read lane `i` of `a` (defaulting to `0` out of bounds). -/
def lane (a : KeccakState) (i : Nat) : UInt64 :=
  a.toArray.getD i 0

/-- 64-bit left circular rotation (`rotl64`). -/
def rotl64 (x : UInt64) (n : UInt64) : UInt64 :=
  let s := n % 64
  if s == 0 then x else (x <<< s) ||| (x >>> (64 - s))

/-- Rotate lane `x` left by `n < 64` bits. -/
def rot (x : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- Linear half of one `Keccak-f[1600]` round: `θ`, then `ρ` and `π`. -/
def linear (a : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  let cAt := fun x ↦ c.toArray.getD x 0
  let a : KeccakState := Vector.ofFn fun i ↦
    lane a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
  (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)

/-- Full `Keccak-f[1600]` round (`θ`, `ρ`, `π`, `χ`, `ι`) for round constant `rc`. -/
def round (a : KeccakState) (rc : UInt64) : KeccakState :=
  let b := linear a
  let a : KeccakState := Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5))
  a.setIfInBounds 0 (lane a 0 ^^^ rc)

/-- 24-round `Keccak-f[1600]` permutation. -/
def keccakF1600 (a : KeccakState) : KeccakState :=
  roundConstants.foldl round a

/-- Pack 8 bytes at `bytes[8 * i .. 8 * i + 7]` into a little-endian 64-bit lane. -/
def littleEndianLane (bytes : List UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun acc k ↦ acc ||| ((bytes.getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64))
    0

/-- Absorb one 136-byte (17-lane) rate block into `state` and permute via `keccakF1600`. -/
def absorbBlock (state : KeccakState) (block : List UInt8) : KeccakState :=
  keccakF1600 (Vector.ofFn fun i ↦
    if i.val < 17 then lane state i ^^^ littleEndianLane block i else lane state i)

/-- Pad the final `< 136`-byte tail block with `first` (`0x01`) and `padLast` (`0x80`). -/
def padBlock (first : UInt8) (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rateBytes - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ first)).modify (rateBytes - 1) (· ^^^ padLast)

/-- Absorb `wholeBlockCount` full 136-byte blocks followed by the padded final block. -/
def absorb (first : UInt8) : Nat → KeccakState → List UInt8 → KeccakState
  | 0, state, data => absorbBlock state (padBlock first data)
  | wholeBlockCount + 1, state, data =>
      let state' := absorbBlock state (data.take rateBytes)
      absorb first wholeBlockCount state' (data.drop rateBytes)

/-- Pure `Keccak-256` returning the 4 little-endian 64-bit digest lanes. -/
def keccak256Digest (data : List UInt8) : Digest256 :=
  let state := absorb padFirst (data.length / rateBytes) (Vector.replicate 25 0) data
  #v[lane state 0, lane state 1, lane state 2, lane state 3]

/-- Unpack one 64-bit word into 8 little-endian bytes. -/
def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun k ↦ (w >>> (8 * k).toUInt64).toUInt8

/-- Unpack a 4-lane `Digest256` into 32 bytes. -/
def digestToBytes (d : Digest256) : List UInt8 :=
  d.toList.flatMap wordBytes

/-- Pure `Keccak-256` over `List UInt8` returning 32 bytes. -/
def keccak256List (data : List UInt8) : List UInt8 :=
  digestToBytes (keccak256Digest data)

/-- Pure `Keccak-256` over `ByteArray` returning a 32-byte `ByteArray`. -/
def keccak256 (data : ByteArray) : ByteArray :=
  ⟨(keccak256List data.data.toList).toArray⟩

/-- Keccak multi-rate `pad10*1` domain separator (`0x01 ... 0x80`) on `ByteArray`. -/
def pad101 (msg : ByteArray) : ByteArray :=
  let rem := msg.size % rateBytes
  let padLen := rateBytes - rem
  if padLen == 1 then
    msg.push 0x81
  else
    let withStart := msg.push 0x01
    let withZeros := (List.replicate (padLen - 2) (0 : UInt8)).foldl ByteArray.push withStart
    withZeros.push 0x80

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := by
  simp [wordBytes]

theorem digestToBytes_length (d : Digest256) : (digestToBytes d).length = 32 := by
  rcases d with ⟨⟨l⟩, harr⟩
  have hlen : l.length = 4 := harr
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp [digestToBytes, Vector.toList, wordBytes]

theorem keccak256List_length (data : List UInt8) : (keccak256List data).length = 32 :=
  digestToBytes_length (keccak256Digest data)

theorem keccak256_size (data : ByteArray) : (keccak256 data).size = 32 := by
  simp only [keccak256, ByteArray.size, List.size_toArray]
  exact keccak256List_length data.data.toList

end EvmYul.SpongeHash.Keccak256

namespace ffi

@[extern "sha256"]
opaque sha256 (input : @& ByteArray) (len : USize) : ByteArray

def SHA256 (d : ByteArray) : Except String ByteArray :=
  pure <| sha256 d d.size.toUSize

@[extern "blake2compressb64"]
opaque BLAKE2Compress (input : @& ByteArray) : ByteArray

def BLAKE2 (d : ByteArray) : Except String ByteArray := do
  if d.size != 213                    then throw "error"
  if d[212]! ∉ [0, 1].map Nat.toUInt8 then throw "error"
  return BLAKE2Compress d

/-- Pure zero-filled `ByteArray` (no `@[extern]` override on proof path). -/
def ByteArray.zeroes (n : USize) : ByteArray := ⟨Array.replicate n.toNat 0⟩

/-- Pure, kernel-reducible 25-lane Ethereum `Keccak-256` (`Except` wrapper). -/
def KECCAK256 (d : ByteArray) : Except String ByteArray :=
  pure <| EvmYul.SpongeHash.Keccak256.keccak256 d

/-- Pure, kernel-reducible 25-lane Ethereum `Keccak-256` (zero `@[extern]` / `@[implemented_by]`). -/
def KEC (data : ByteArray) : ByteArray :=
  EvmYul.SpongeHash.Keccak256.keccak256 data

end ffi
