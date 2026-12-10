import EvmYul.SpongeHash.Keccak256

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
