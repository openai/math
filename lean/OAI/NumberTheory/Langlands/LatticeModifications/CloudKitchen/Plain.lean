module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Gram
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear

/-!
# Grammar on plain cells
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open Dust Soot
open scoped Ac

set_option autoImplicit false

/-- On ordinary cells the single Gram column reads the ordinary wire
by the unit identification. Statement with literal equality, through
`Flat`. -/
theorem gram_plain {N : Ac.{0}} [Tensor N] {ar : Badges → ℕ+}
    {w : Weave N Badge} {B : Badges}
    (v : w.toMill.Valid B) (f : w.Flat B)
    (g : Gram w.toMill ar)
    {A} (h : A ⊆ B) (t : Hue ar) :
    ArrowEq (g.coeff (w := w) ⟨A, ∅⟩ t)
      ((tRUnit (w.b.v A)).inv ≫ₐ w.b.v A ◁ₐ g.book.unit) := by
  unfold Gram.coeff Raster.frost Raster.flip
  rw [ite_eq_left (by simp [Raster.low])]
  unfold Gram.focus
  refine ((f A h _).seq .rfl).trans (.ofEq ?_)
  rw [Mor.seq_assoc, ← wl_seq, g.proj_unit v]

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
