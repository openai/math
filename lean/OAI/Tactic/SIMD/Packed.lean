module
public import OAI.Tactic.SIMD.Basic
public import OAI.Tactic.SIMD.Lane

public section
namespace OAI.Tactic.SIMD

/-- Input table stored in a single big natural. Layout: bit k of encoded row i
at position `k * n + i`. See `lane` for the extraction of one row. -/
@[expose] def Table.packed {α : Type} [Codec α] (n x : Nat) : Table α where
  size := n
  row i := Codec.decode (if i < n then lane n _ x i else 0)

end OAI.Tactic.SIMD
