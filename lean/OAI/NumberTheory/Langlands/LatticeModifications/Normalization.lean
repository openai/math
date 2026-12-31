module

public import OAI.NumberTheory.Langlands.LatticeModifications.Associate
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
public import OAI.NumberTheory.Langlands.Witt.Primitive
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.Witt.Normalize

/-!
# Normalization of tags

Over complete algebraically closed fields a tag can be replaced by a
standard tag without changing strings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]

namespace Tag

lemma primitive (t : Tag p K) : Witt.Primitive t.α := by
  obtain ⟨_,hs,h⟩ := t.deep
  have hp : 0 < Real.log p :=
    Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))
  exact Witt.primitive_of_sub_mem_bracket (div_pos hs hp) h

/-- Choice of standard normalization and comparison unit. -/
structure Normalization (t : Tag p K) where
  q : unitBall K
  small : ‖q‖ < 1
  factor : (WittVector p (unitBall K))ˣ
  eqn : (standard p q small).α = t.α * factor.val
  norm : ‖q‖ = ‖t.α.coeff 0‖
  factor_deep : ∀ s, t.α - p ∈ Tags.integralDepth p K s →
    factor.val - 1 ∈ Tags.integralDepth p K s

end Tag

namespace Tags

/-- Associated standard tags. -/
def associateNormalize (π : E ≃ E) {t : P.Panel → Tag p K}
    (z : ∀ i, (t i).Normalization) :
    Associate (ofTag P π t)
      (ofTag P π (fun i => Tag.standard p (z i).q (z i).small)) where
  factor i := (z i).factor
  tag_eq i := (z i).eqn
  sameF := rfl

end Tags
end OAI.NumberTheory.Langlands.LatticeModifications
