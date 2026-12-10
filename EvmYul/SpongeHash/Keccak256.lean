import EvmYul.FFI.ffi

/-!
# Pure Lean 25-Lane `Keccak-f[1600]` & Ethereum `Keccak-256` Sponge

Re-exports `EvmYul.SpongeHash.Keccak256` defined in `EvmYul.FFI.ffi` (kept inside
`EvmYul.FFI.ffi` with zero extra imports so `evmyul_EvmYul_FFI_ffi.so` remains
self-contained for `--load-dynlib` runners).
-/
