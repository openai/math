module

public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.Uniformizer
import OAI.MeasureTheory.Langlands.HaarProb
import OAI.NumberTheory.Langlands.FiniteRS.ConeBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extracting a determinant slice from the pivot functional equation
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Hess

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure

private local instance : MeasurableSpace Circle := borel _
private local instance : BorelSpace Circle := ⟨rfl⟩

private lemma circle_int (k : ℤ) :
    ∫ z : Circle, (z : ℂ)^k ∂(haarProb Circle) = if k = 0 then 1 else 0 := by
  split
  · next hk => simp [hk]
  next hk =>
    let a := Circle.exp (Real.pi / k)
    have h : (a:ℂ)^k = -1 := by
      rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul,
        mul_div_cancel₀ _ (by exact_mod_cast hk), Circle.coe_exp, Complex.exp_pi_mul_I]
    have eq := integral_mul_left_eq_self (μ := haarProb Circle) (fun z : Circle => (z:ℂ)^k) a
    simp_rw [Circle.coe_mul, mul_zpow, h, integral_const_mul] at eq
    rw [neg_one_mul] at eq
    exact neg_eq_self.mp eq

private lemma coefficient {A : Type} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
    (f : A → ℂ) (d : A → ℤ) (hf : Integrable f μ) (hd : Measurable d)
    (c : ℂ) (i : ℤ) (h : ∀ z : Circle,
      ∫ x, f x * (z:ℂ) ^ d x ∂μ = c * (z:ℂ)^i) :
    ∫ x, (if d x = i then f x else 0) ∂μ = c := by
  let F x (z : Circle) := f x * (z:ℂ) ^ (d x - i)
  have hi : Integrable (Function.uncurry F) (μ.prod (haarProb Circle)) := by
    let g := hf.comp_fst (haarProb Circle)
    apply g.mono
    · apply g.aestronglyMeasurable.mul
      exact (by fun_prop : Measurable (fun p : A × Circle =>
        (p.2:ℂ) ^ (d p.1 - i))).aestronglyMeasurable
    · simp [Function.uncurry, F]
  have h₁ x : ∫ z, F x z ∂(haarProb Circle) = if d x = i then f x else 0 := by
    simp [F, integral_const_mul, circle_int, sub_eq_zero]
  have h₂ z : ∫ x, F x z ∂μ = c := by
    simp_rw [F, zpow_sub₀ (Circle.coe_ne_zero z), ← mul_div_assoc, integral_div, h]
    exact mul_div_cancel_right₀ _ (zpow_ne_zero _ (Circle.coe_ne_zero z))
  simpa only [h₁,h₂,integral_const,probReal_univ,one_smul] using integral_integral_swap hi

open BZ FiniteRS MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K] {m d : ℕ}

local notation "P" => MGL m K × Matrix (Fin m) (Fin d) K

/-- Suppose we have a test with primal integral identically a nonzero
constant; extract the corresponding nonzero coefficient of the dual. -/
public theorem dual_slice_nonzero
    {ψ : AddCharacter K} {π τ : Irr K} {μ : Measure (MGL m K)}
    [SFinite (dualMeasure ψ μ d)]
    {W : MGL (m+d) K → ℂ} {W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}
    (h1 : PivotResults ψ π τ μ W W' Φ)
    (h2 : PivotResults ψ π τ μ W W' (ψ.fourierVec Φ))
    (hd : 0 < d) (hc : Cuspidal π.rep) {c : ℂ} (hne : c ≠ 0)
    (hP : ∀ s, ∫ g, primal W W' Φ s g ∂μ = c)
    {i : ℤ} (hi : (signedGamma ψ π τ).HasDegree (resCard K) i) :
    let Z (p : P) :=
      if ordInt (det p.1 : K) = i then
        W (pivot p.1 p.2) * W' p.1 * ψ.fourierVec Φ (columnTest p.1 p.2)
      else 0
    Integrable Z (dualMeasure ψ μ d) ∧ ∫ p, Z p ∂dualMeasure ψ μ d ≠ 0 := by
  let f (p : P) := W (pivot p.1 p.2) * W' p.1 * ψ.fourierVec Φ (columnTest p.1 p.2)
  let g := signedGamma ψ π τ
  let b : ℂ := 1-d/2
  let val (p : P) := dg p.1
  have vm : Measurable val := lc_dg.continuous.measurable.comp measurable_fst
  have hf : Integrable f (dualMeasure ψ μ d) := by
    have eq : dual W W' (ψ.fourierVec Φ) b = f := by
      ext; rw [dual, show b-1+d/2 = 0 by unfold b; ring]; simp [f]
    rw [← eq]
    exact (h2.dual_cusp hd hc b).integrable
  constructor
  · change Integrable (fun p => if val p = i then f p else 0) _
    have h : MeasurableSet {p | val p = i} := measurableSet_eq_fun vm measurable_const
    refine (hf.indicator h).congr (Filter.Eventually.of_forall fun p => ?_)
    simp [Set.indicator]
  · refine ne_of_eq_of_ne (coefficient f val hf vm (g b * c) i ?_)
      (mul_ne_zero (hi.ne_zero b) hne)
    intro z
    obtain ⟨s,hs⟩ := Q_surj (one_lt_resCard K) _ z.coe_ne_zero
    have eg : g (b+s) = g b * (z:ℂ)^i := by
      unfold g
      rw [hi.apply_add, ← hs, Q_apply_exp, ← Complex.exp_int_mul]
      push_cast
      ring_nf
    have eq : (fun p => f p * (z:ℂ)^val p) = dual W W' (ψ.fourierVec Φ) (b+s) := by
      ext p
      rw [dual, show b+s-1+d/2 = s by unfold b; ring, nu_dg, hs]
    rw [eq, ← (h2.dual_cusp hd hc _).eq, h1.fe,
      Mer.mul_apply_reg (MerUnits.val_mem_Reg.mpr (hi.ord _).ge) (h1.primal_cusp hd hc _).reg,
      (h1.primal_cusp hd hc _).eq, hP]
    change g (b+s) * _ = _
    rw [eg]
    ring

end OAI.RepresentationTheory.Langlands.SCusp.Hess
