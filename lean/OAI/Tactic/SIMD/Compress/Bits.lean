module

import OAI.Tactic.SIMD.Compress.Decode

/-! Bulk bit operations for the compressor. -/

namespace OAI.Tactic.SIMD.Compress

namespace Bits

/-- Masks for counting bits in parallel. -/
public structure Masks where
  one : Nat
  two : Nat
  nibble : Nat
  sum : Nat

public def masks (bits : Nat) : Masks :=
  let z := ones ((bits+31)/32*32)
  ⟨z / 3, z / 5, z / 17, (z / 0xffff_ffff)*0xff000000⟩

/-- Count (< 2^32−1 bits; masks must be long enough). -/
public def Masks.pop (m : Masks) (x : Nat) : Nat :=
  let x := x - ((x >>> 1) &&& m.one)
  let x := (x &&& m.two) + ((x >>> 2) &&& m.two)
  let x := (x + (x >>> 4)) &&& m.nibble
  let sums := (x * 0x01010101) &&& m.sum
  (sums >>> 24) % 0xffff_ffff

partial def small (off : Nat) (x : UInt64) (out : Array Nat) : Array Nat :=
  if x == 0 then out
  else
    let y := x &&& (x-1)
    small off y (out.push (off + (x ^^^ y).log2.toNat))

partial def indices (off words x : Nat) (out : Array Nat) : Array Nat :=
  if x == 0 then out
  else if words < 16 then
    indices (off+64) (words-1) (x >>> 64) (small off x.toUInt64 out)
  else
    let half := words/2
    let shift := half*64
    let out := indices off half (x &&& ones shift) out
    indices (off+shift) (words-half) (x >>> shift) out

public def positions (n x : Nat) (count := 0) :=
  indices 0 ((n+63)/64) x (Array.emptyWithCapacity count)

end Bits

end OAI.Tactic.SIMD.Compress
