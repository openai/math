module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Exponential and logarithm calculus in real Banach algebras
-/

open Filter Topology NormedSpace
open scoped ContDiff

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MatLie

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- For local use. -/
abbrev ratAlgebra : NormedAlgebra ℚ A :=
  NormedAlgebra.restrictScalars ℚ ℝ A

attribute [local instance 80] ratAlgebra

lemma contDiff_exp : ContDiff ℝ ω (exp : A → A) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (exp_analytic x).contDiffAt

private lemma strict :
    HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 :=
  hasStrictFDerivAt_exp_zero

/-- Local logarithm at one. -/
def mlog : A → A := strict.localInverse _ _ _

lemma eventually_mlog_exp : ∀ᶠ x : A in 𝓝 0, mlog (exp x) = x :=
  strict.eventually_left_inverse

lemma eventually_exp_mlog : ∀ᶠ x : A in 𝓝 1, exp (mlog x) = x := by
  rw [← exp_zero]
  exact strict.eventually_right_inverse

@[simp] lemma mlog_one : mlog (1 : A) = 0 := by
  simpa using (eventually_mlog_exp (A := A)).self_of_nhds

lemma contDiffAt_mlog : ContDiffAt ℝ ω mlog (1 : A) := by
  rw [← exp_zero]
  exact contDiff_exp.contDiffAt.to_localInverse strict.hasFDerivAt (by simp)

lemma hasFDerivAt_mlog : HasFDerivAt mlog (1 : A →L[ℝ] A) 1 := by
  nth_rw 2 [← exp_zero]
  exact strict.to_localInverse.hasFDerivAt

lemma tendsto_mlog : Tendsto mlog (𝓝 (1 : A)) (𝓝 0) := by
  simpa using (contDiffAt_mlog (A := A)).continuousAt.tendsto

lemma hasStrictFDerivAt_prod_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L M : E →L[ℝ] A) :
    HasStrictFDerivAt (fun x ↦ exp (L x) * exp (M x)) (L + M) 0 := by
  have h (T : E →L[ℝ] A) : HasStrictFDerivAt (exp ∘ T) T 0 := by
    have h : HasStrictFDerivAt exp (1 : A →L[ℝ] A) (T 0) := by
      rw [map_zero]
      exact strict
    exact h.comp 0 T.hasStrictFDerivAt
  simpa [Function.comp_def, add_comm] using! (h L).mul' (h M)

/-- Exponential curve derivative at zero. -/
lemma hasDerivAt_curve (x : A) : HasDerivAt (fun t : ℝ ↦ exp (t • x)) x 0 := by
  simpa using hasDerivAt_exp_smul_const x (0 : ℝ)

lemma curve_injective {x y : A} (h : ∀ t : ℝ, exp (t • x) = exp (t • y)) : x = y :=
  (hasDerivAt_curve x).unique (by simp_rw [h]; exact hasDerivAt_curve y)

lemma hasDerivAt_conj (x y : A) :
    HasDerivAt (fun t : ℝ ↦ exp (t • x) * y * exp (t • -x)) (x * y - y * x) 0 := by
  simpa [sub_eq_add_neg] using!
    ((hasDerivAt_curve x).mul_const y).mul (hasDerivAt_curve (-x))
/-- One-parameter exponential. -/
def expLine (x : A) : Multiplicative ℝ →ₜ* A where
  toFun t := exp (t.toAdd • x)
  map_one' := by simp
  map_mul' t s := by
    change exp ((t.toAdd + s.toAdd) • x) = _
    rw [add_smul, exp_add_of_commute]
    exact ((Commute.refl _).smul_left _).smul_right _
  continuous_toFun := by
    have h : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_id
    exact exp_continuous.comp (h.smul continuous_const)

lemma expLine_apply (x : A) (t : ℝ) : expLine x (.ofAdd t) = exp (t • x) := by rfl

end OAI.NumberTheory.Langlands.MatLie
