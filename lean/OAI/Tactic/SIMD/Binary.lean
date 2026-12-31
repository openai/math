module

/-! Bulk read for generating proof terms from binary certificates. -/

namespace OAI.Tactic.SIMD

private def limb (bytes : ByteArray) (start len : Nat) : Nat := Id.run do
  let mut x : UInt64 := 0
  for i in [:len] do
    x := x ||| (bytes[start+i]!.toUInt64 <<< (8*i.toUInt64))
  return x.toNat

private partial def readAux (bytes : ByteArray) (start len : Nat) : Nat :=
  if len ≤ 8 then limb bytes start len
  else
    let m := ((len+7)/8/2)*8
    readAux bytes start m ||| (readAux bytes (start+m) (len-m) <<< (8*m))

/-- Decode a block of bytes, little-endian. Requires range in bounds.
As usual for bulk numerals keep lengths moderate. -/
public def readNatLE (bytes : ByteArray) (start len : Nat) : Nat :=
  readAux bytes start len

end OAI.Tactic.SIMD
