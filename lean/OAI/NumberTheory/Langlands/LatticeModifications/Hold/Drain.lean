module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-!
# Evaluating tapes in a meal
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Cuisine
open scoped Ac
namespace Hold
variable {I : Type} {M : Machine I} {U : UFrame I} {p : Lamps M}
 {a b c d : Batch M.N}
variable [Serre.Available.{0}]

lemma meal_id : mealMap U p (Tape.id M a) = aid _ := by
  unfold mealMap
  unfold meal
  rw [← ULPlan.totalMap_aid]
  apply ULPlan.totalMap_congr
  apply Eventually.of_forall
  intro i
  exact (congrArg (p i).eye.map (Tape.fire_id _ i)).trans ((p i).eye.map_aid _)

lemma meal_seq (ok : (plank U p).ok (glow p b)) (f : Tape M a b) (g : Tape M b c) :
    mealMap U p f ≫ₐ mealMap U p g = mealMap U p (f.seq g) := by
  unfold mealMap
  rw [ULPlan.totalMap_seq _ _ _ _ _ _ (fun _ _ => ok)]
  apply ULPlan.totalMap_congr
  exact Eventually.of_forall fun i => ((congrArg (p i).eye.map (Tape.fire_seq f g i)).trans ((p i).eye.map_seq _ _)).symm

lemma meal_same {f g : Tape M a b} (h : f.Same U g) :
    mealMap U p f = mealMap U p g :=
  ULPlan.totalMap_congr _ (h.fire.mono fun i => congrArg (p i).eye.map)

lemma meal_square {f : Tape M a b} {g : Tape M b d} {r : Tape M a c} {s : Tape M c d}
    (b_ok : (plank U p).ok (glow p b)) (c_ok : (plank U p).ok (glow p c))
    (h : (f.seq g).Same U (r.seq s)) :
    mealMap U p f ≫ₐ mealMap U p g = mealMap U p r ≫ₐ mealMap U p s := by
  rw [meal_seq b_ok, meal_seq c_ok, meal_same h]

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
