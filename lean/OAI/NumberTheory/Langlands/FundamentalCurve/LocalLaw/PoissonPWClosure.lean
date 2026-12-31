module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PoissonPW
import OAI.NumberTheory.Langlands.SU2.PoissonCoeff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Poisson facts for slit laws
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open _root_.MeasureTheory Set
open scoped Analysis.Langlands.Frobenius

private lemma range_radius {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t/2) ∈ Icc 0 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

private lemma strict_radius {t : ℝ} (ht : 0 < t) : Real.exp (-t/2) ∈ Ioo 0 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

private lemma bound {G : Type} (σ : SU2 → G) {r : ℝ} (hr : r ∈ Ioo 0 1) (g) :
    SU2.poissonPush σ r g ≤ ((1-r)^2)⁻¹ := by
  have h : 0 < (1-r)^2 := pow_pos (sub_pos.mpr hr.2) _
  have l u : SU2.poisson r u ≤ ((1-r)^2)⁻¹ :=
    inv_anti₀ h (SU2.poisson_denom_bound hr.1.le u)
  unfold SU2.poissonPush
  split
  · rw [one_le_inv₀ h]
    nlinarith [hr.1,hr.2]
  · dsimp only
    split
    · exact l _
    · linarith [l (Function.invFun σ g),l (-(Function.invFun σ g))]

private lemma rate_eq {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (pRate n t : ℂ) = ((Real.exp (-t/2) : ℝ) : ℂ)^(n-1) / n := by
  norm_cast
  rw [pRate, ← Real.exp_nat_mul, Nat.cast_sub hn,Nat.cast_one]
  rw [show -(((n:ℝ)-1)/2)*t = ((n:ℝ)-1)*(-t/2) by ring]

public theorem poissonPW : PoissonPW := by
  intro G _ _ _ _ _ σ h
  have p {t} (ht : 0 ≤ t) : IsProbabilityMeasure (pMeasure σ t) := by
    constructor
    rw [pMeasure,withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact SU2.lintegral_poissonPush h (range_radius ht)
  have m t : Measurable (pDensity σ t) := SU2.measurable_poissonPush h _
  have pos t g : 0 ≤ pDensity σ t g :=
    SU2.poissonPush_nonneg σ (Real.exp_pos _).le _
  refine ⟨fun _ => m _,fun _ => pos _,fun ht => bound σ (strict_radius ht),
    fun ht => SU2.continuous_poissonPush h (strict_radius ht), p, ?_⟩
  intro t ht X
  apply Matrix.ext
  intro i j
  let l := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  have := p ht
  have f : Integrable X.ρ (pMeasure σ t) :=
    X.urep.continuous_ρ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change l _ = _
  rw [← l.integral_comp_comm f,pMeasure,
    integral_withDensity_eq_integral_toReal_smul (m t).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pos t _), Complex.real_smul]
  refine (SU2.integral_poissonPush_entry h (range_radius ht) X i j).trans ?_
  rw [← rate_eq (Nat.zero_le _ |>.trans_lt i.isLt),
    Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  split <;> simp

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
