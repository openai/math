module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Jets
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import OAI.NumberTheory.Transcendence.Exponential.ME.JetFormula

/-! # Jets and analytic order

At regular points the arithmetic jets detect the order of vanishing.
Also relate leading Taylor coefficient and leading arithmetic jet;
this lets us estimate jets from smallness without bounds on the
coordinate change itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

open PowerSeries

private lemma shift (n : ℕ) (p : PowerSeries ℂ) :
    coeff n (X^n * p) = constantCoeff p := by
  simpa using coeff_X_pow_mul p n 0

private lemma factor (n : ℕ) (p : PowerSeries ℂ) {z : PowerSeries ℂ}
    (h : constantCoeff z = 0) :
    coeff n (z^n * p) = coeff 1 z ^ n * constantCoeff p := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr h
  rw [mul_pow, mul_assoc, shift, map_mul, map_pow, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff]

lemma leading_change {f g m : ℂ → ℂ} {x : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) (hm : AnalyticAt ℂ m x)
    (ho : (n : ℕ∞) ≤ analyticOrderAt f (g x)) :
    coeff n (taylorSeries x (m * (f ∘ g))) =
      m x * deriv g x ^ n * coeff n (taylorSeries (g x) f) := by
  obtain ⟨q, hq, eq⟩ := (natCast_le_analyticOrderAt hf).mp ho
  have eq' : (m * (f ∘ g)) =ᶠ[𝓝 x] (fun t => (g t - g x)^n * ((m * (q ∘ g)) t)) := by
    filter_upwards [hg.continuousAt.eventually eq] with t ht
    simp only [Pi.mul_apply, Function.comp_apply, ht, smul_eq_mul, mul_left_comm]
  simp only [smul_eq_mul] at eq
  rw [taylorSeries_congr eq, taylorSeries_congr eq']
  have h₁ : AnalyticAt ℂ (fun y => y - g x) (g x) := by fun_prop
  have h₂ : AnalyticAt ℂ (fun t => g t - g x) x := by fun_prop
  rw [taylorSeries_fun_mul (h₁.fun_pow n) hq, taylorSeries_fun_pow h₁,
    taylorSeries_fun_mul (h₂.fun_pow n) (hm.mul (hq.comp hg)), taylorSeries_fun_pow h₂,
    factor _ _ (by simp), taylorSeries_fun_sub_center, shift]
  simp [mul_comm, mul_left_comm, mul_assoc]

variable {k d L : ℕ}

open Point

private lemma arc_test {p : ℂ → Point} {P : Point} (hp : LocalArc p P)
    (v : Frame) (Q : ArrayCoeff k d L) (r : ℕ) :
    (P.state v).testSeries Q r = taylorSeries 0 ((fun t => (p t).s^(12*k)) *
      ((testFn Q r v ∘ ofComplex) ∘ fun t => ((p t).z : ℂ))) := by
  rw [← hp.test_eq]
  congr 1
  ext t
  simp

lemma holo_testFn (Q : ArrayCoeff k d L) (r : ℕ) (v : Frame) :
    MDiff (testFn Q r v) := (log_columns _ _).holo

variable {P : Point}

theorem ord_iff_jet (hs : P.s ≠ 0) (ha : E₄ P.z ≠ 0)
    (v : Frame) (Q : ArrayCoeff k d L) (r n : ℕ) :
    (n : ℕ∞) ≤ ord P.z (testFn Q r v) ↔
      ∀ i < n, coeff i ((P.state v).testSeries Q r) = 0 := by
  obtain ⟨p, hp⟩ := exists_arc hs ha
  have dz : deriv (fun t => ((p t).z : ℂ)) 0 ≠ 0 := by
    rw [hp.deriv_z, Point.A]
    exact div_ne_zero (by simp [ha, hs]) two_pi_I_ne_zero
  have hg := (an (holo_testFn Q r v) (p 0).z).comp
    (f := fun t => ((p t).z : ℂ)) hp.z
  have hm := hp.s.fun_pow (12*k)
  rw [arc_test hp, ← natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hm.mul hg),
    analyticOrderAt_mul hm hg, analyticOrderAt_comp_of_deriv_ne_zero hp.z dz,
    hm.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ hp.ne), zero_add, hp.zero, ord]

theorem coeff_jet (hs : P.s ≠ 0) (ha : E₄ P.z ≠ 0)
    (v : Frame) (Q : ArrayCoeff k d L) (r n : ℕ)
    (ho : (n : ℕ∞) ≤ ord P.z (testFn Q r v)) :
    coeff n ((P.state v).testSeries Q r) =
      P.s^(12*k) * (2 * P.s^2 * P.A / (ω))^n *
      coeff n (taylorSeries (P.z : ℂ) (testFn Q r v ∘ ofComplex)) := by
  obtain ⟨p, hp⟩ := exists_arc hs ha
  rw [arc_test hp, leading_change _ hp.z (hp.s.fun_pow _), hp.deriv_z, hp.zero]
  · rw [hp.zero]
    exact ho
  · exact an (holo_testFn Q r v) _

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
