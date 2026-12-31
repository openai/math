module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam

/-!
# Many-color validity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open scoped Ac ENNReal
open FundamentalCurve Filter Topology TimeGroup

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {X Y Z : C}

structure Flares (S : Scope C) (n : ℕ) where
  cost : Fin n → {X Y : C} → S.A X Y → ℝ≥0∞
  action : S.sys.RightAct (Fin n → Time)

namespace Flares
variable {n : ℕ} (r : S.Flares n)

abbrev diag : Time →* (Fin n → Time) where
  toFun z _ := z
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev here (i : Fin n) : Time →* (Fin n → Time) where
  toFun z j := if j = i then z else 1
  map_one' := funext fun _ => by simp
  map_mul' z w := funext fun j => by by_cases hj : j = i <;> simp [hj]

abbrev beam (i : Fin n) : S.Beam where
  cost := r.cost i
  action := r.action.comp (here i)

abbrev total : S.Beam where
  cost f := ∑ i, r.cost i f
  action := r.action.comp diag

abbrev shift (z : Fin n → Time) : S.Shift S := ⟨r.action.act z⟩
abbrev tr (z) (f : S.A X Y) := (r.shift z).arr f

structure Valid : Prop where
  beam i : (r.beam i).Valid
  cont : r.action.IsContinuous
  scale (z : Fin n → Time) (i) {X Y : C} (f : S.A X Y) :
    r.cost i (r.tr z f) = ENNReal.ofReal (TimeGroup.scale (z i)) * r.cost i f

theorem rat {f : S.A X Y} :
    r.total.rat f ↔ ∀ i, (r.beam i).rat f := by
  show ∑ i, (r.beam i).cost f ≠ ⊤ ↔ _
  rw [ENNReal.sum_ne_top]; simp [Beam.rat]

theorem height {f : S.A X Y} (h : r.total.rat f) :
    r.total.height f = ∑ i, (r.beam i).height f :=
  ENNReal.toReal_sum (s := Finset.univ) (fun i _ => r.rat.mp h i)

theorem zero {f : S.A X Y} (h : r.total.cost f = 0) (i) :
    (r.beam i).cost f = 0 := by
  exact le_zero_iff.mp ((Finset.single_le_sum (f := fun i => r.cost i f)
    (fun _ _ => bot_le) (Finset.mem_univ i)).trans_eq h)

theorem clear {f : S.A X Y} (h : r.total.score.Clear f) (i) :
    (r.beam i).score.Clear f :=
  (r.beam i).clear_iff.mpr (r.zero (r.total.clear_iff.mp h) i)

lemma cost_total (f : S.A X Y) : r.total.cost f = ∑ i, (r.beam i).cost f := rfl

end Flares

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
