module

public import OAI.NumberTheory.Langlands.BTDefs

/-!
# Solar maps of BT spaces

The per-row property behind specialization (P1 calculus).
A solar map preserves norms about base points, shifts and order.
These suffice to give all radial laws and pairwise gap contraction.
On lamps they define prisms.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]

structure IsSolar (o : X) (p : Y) (f : X → Y) : Prop where
  norm (x : X) : d₂ (f x) p = d₂ x o
  map_shift (x : X) (s : ℝ) : f (shift x s) = shift (f x) s
  monotone : Monotone f

end OAI.NumberTheory.Langlands
