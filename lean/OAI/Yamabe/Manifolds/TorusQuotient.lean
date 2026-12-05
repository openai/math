module

public import Mathlib.Analysis.Normed.Group.AddCircle

namespace OAI

/-!
Torus quotient, logarithm in centred coordinates. Used for unit-period tori.
-/

public section
noncomputable section

open Filter Topology Set

namespace Yamabe.Manifolds

/-- Representative of an additive circle point in [-1/2,1/2). -/
def circleLog (x : UnitAddCircle) : ℝ := (AddCircle.equivIco (1:ℝ) (-(1/2)) x).val

@[simp]
lemma coe_circleLog (x : UnitAddCircle) : (circleLog x : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

lemma circleLog_mem (x : UnitAddCircle) : circleLog x ∈ Ico (-(1/2)) (1/2) := by
  simpa only [circleLog, show -(1/2:ℝ) + 1 = 1/2 by norm_num] using
    (AddCircle.equivIco (1:ℝ) (-(1/2)) x).property

lemma circleLog_coe {x : ℝ} (hx : |x| < 1/2) : circleLog x = x := by
  rcases abs_lt.mp hx with ⟨h₁,h₂⟩
  exact AddCircle.equivIco_coe_of_mem ⟨h₁.le, by linarith⟩

@[simp]
lemma circleLog_zero : circleLog 0 = 0 := by
  rw [← AddCircle.coe_zero, circleLog_coe (by norm_num)]

@[simp]
lemma abs_circleLog (x : UnitAddCircle) : |circleLog x| = ‖x‖ := by
  have h := abs_le.mpr ⟨(circleLog_mem x).1, (circleLog_mem x).2.le⟩
  simpa using ((AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := circleLog x)
    one_ne_zero).mpr (by simpa using h)).symm

lemma circleLog_add {x y : UnitAddCircle} (h : ‖x‖ + ‖y‖ < 1/2) :
    circleLog (x+y) = circleLog x + circleLog y := by
  have h' : |circleLog x + circleLog y| < 1/2 :=
    (abs_add_le _ _).trans_lt (by simpa using h)
  simpa using circleLog_coe h'

lemma continuousAt_circleLog {x : UnitAddCircle} (h : ‖x‖ < 1/2) :
    ContinuousAt circleLog x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (1/2 - ‖x‖) ε, lt_min (sub_pos.mpr h) hε, ?_⟩
  intro y hy
  rw [dist_eq_norm, lt_min_iff] at hy
  have h' : ‖y-x‖ + ‖x‖ < 1/2 := lt_sub_iff_add_lt.mp hy.1
  have h'' := circleLog_add h'
  rw [sub_add_cancel] at h''
  rw [Real.dist_eq, h'', add_sub_cancel_right, abs_circleLog]
  exact hy.2

section
variable {ι : Type*}

/-- Quotient from `ι → ℝ` to the torus. -/
@[expose]
def torusQuotient (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

lemma torusQuotient_apply (x : ι → ℝ) (i : ι) : torusQuotient x i = (x i : UnitAddCircle) := rfl

@[simp]
lemma torusQuotient_zero : torusQuotient (0 : ι → ℝ) = 0 :=
  funext fun _ => AddCircle.coe_zero (1:ℝ)

lemma torusQuotient_add (x y : ι → ℝ) : torusQuotient (x+y) = torusQuotient x + torusQuotient y :=
  funext fun _ => AddCircle.coe_add (1:ℝ) _ _

lemma torusQuotient_neg (x : ι → ℝ) : torusQuotient (-x) = -torusQuotient x :=
  funext fun _ => AddCircle.coe_neg (1:ℝ)

lemma torusQuotient_sub (x y : ι → ℝ) : torusQuotient (x-y) = torusQuotient x - torusQuotient y :=
  funext fun _ => AddCircle.coe_sub (1:ℝ) _ _

lemma torusQuotient_zsmul (n : ℤ) (x : ι → ℝ) : torusQuotient (n • x) = n • torusQuotient x :=
  funext fun _ => AddCircle.coe_zsmul (1:ℝ)

@[fun_prop]
lemma continuous_torusQuotient : Continuous (torusQuotient (ι:=ι)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

/-- Centred representative, [-1/2,1/2) per coordinate. -/
@[expose]
def torusLog (x : UnitAddTorus ι) : ι → ℝ := fun i => circleLog (x i)

lemma torusLog_apply (x : UnitAddTorus ι) (i : ι) : torusLog x i = circleLog (x i) := rfl

@[simp]
lemma torusLog_zero : torusLog (0 : UnitAddTorus ι) = 0 := funext fun _ => circleLog_zero

@[simp]
lemma torusQuotient_torusLog (x : UnitAddTorus ι) : torusQuotient (torusLog x) = x := funext fun _ => coe_circleLog _

lemma torusQuotient_surjective : Function.Surjective (torusQuotient (ι:=ι)) := fun x => ⟨_, torusQuotient_torusLog x⟩

variable [Fintype ι]

lemma torusLog_torusQuotient {x : ι → ℝ} (h : ‖x‖ < 1/2) : torusLog (torusQuotient x) = x :=
  funext fun i => circleLog_coe ((norm_le_pi_norm x i).trans_lt h)

@[simp]
lemma norm_torusLog (x : UnitAddTorus ι) : ‖torusLog x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa [torusLog_apply] using norm_le_pi_norm x i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa [torusLog_apply] using norm_le_pi_norm (torusLog x) i

lemma torusLog_add {x y : UnitAddTorus ι} (h : ‖x‖ + ‖y‖ < 1/2) :
    torusLog (x+y) = torusLog x + torusLog y :=
  funext fun i => circleLog_add ((add_le_add (norm_le_pi_norm x i) (norm_le_pi_norm y i)).trans_lt h)

lemma continuousAt_torusLog {x : UnitAddTorus ι} (h : ‖x‖ < 1/2) :
    ContinuousAt torusLog x :=
  continuousAt_pi.mpr fun i =>
    (continuousAt_circleLog ((norm_le_pi_norm x i).trans_lt h)).comp (f := fun y : UnitAddTorus ι ↦ y i) (continuous_apply i).continuousAt

end

end Yamabe.Manifolds

end

end

end OAI
