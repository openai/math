module

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Telescope
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge

/-!
# Plate comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter

variable {I : Type} {M : Machine I} {p : Lamps M} {s : Station I}
    {x : Qty} {P Q R : Plate p}

-- Variant of Spinner.lean
lemma OrdLE.via (a : OrdLE s x P Q) (b : OrdLE s x Q R) : OrdLE s x P R := by
  intro A m h
  have y := Tendsto.add (a A m h) (b A m h)
  rw [zero_add] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y ?_ ?_
  · intro i
    exact div_nonneg ((p i).gap_nonneg ..) ((s.s i).unit_pos _).le
  · intro i
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((p i).gap_triangle ..) ((s.s i).unit_pos _).le

lemma BiOrd.trans (a : BiOrd s x P Q) (b : BiOrd s x Q R) : BiOrd s x P R :=
  ⟨a.1.via b.1,b.2.via a.2⟩

lemma OrdLE.adjoint {z : Scalars p} (a : OrdLE s x (P.push z) Q) :
    OrdLE s x P (Q.pull z) := by
  intro A m h
  apply Tendsto.congr _ (a A m h)
  exact fun i => congrArg (· / _) ((p i).gap_gc _ _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
