module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cousin
public import OAI.NumberTheory.Langlands.ULPlan.TotalJump
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-! Revision on meals -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine ULPlan

variable {s : Station I} {R : M.Revision} {p q : Batch M.N}
variable (cv : s.TwinCover M R) (L : Lamps M)

include cv in
theorem revision_value (hp : s.Holds p) :
    ∀ᶠ i in s.U.f, M.value p i = (M.revise R).value p i := by
  filter_upwards [cv, hp] with i k a
  exact Machine.same_wire k a

variable [Serre.Available.{0}]

abbrev revisionJump (cv : s.TwinCover M R) (L : Lamps M) (hp : s.Holds p) :
    IsoA (meal s.U L p) (meal (M := M.revise R) s.U L p) :=
  rankedJump ((revision_value cv hp).mono fun i h => congrArg (L i).eval.obj h)

omit [Serre.Available.{0}] in
private theorem jump_eq {C : Ac} {x y x' y' : C} {f : Mor x y} {g : Mor x' y'}
    (e : ArrowEq f g) : f ≫ₐ jump y y' = jump x x' ≫ₐ g := by
  cases e; simp

theorem Cousin.natural {f : Tape M p q} {g : Tape (M.revise R) p q} (h : Cousin s f g) :
    mealMap s.U L f ≫ₐ (revisionJump h.cover L h.tgt).hom =
      (revisionJump h.cover L h.src).hom ≫ₐ mealMap (M := M.revise R) s.U L g := by
  apply rankedJump_square
  filter_upwards [h.cover, h.src, h.tgt, h.twin] with i k a b c
  exact jump_eq ((Machine.same_fire k a b c).map (L i).eye.view)

