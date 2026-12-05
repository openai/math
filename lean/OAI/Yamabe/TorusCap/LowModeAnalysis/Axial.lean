module

public import OAI.Yamabe.Manifolds.ThreeTorus
public import OAI.Yamabe.Manifolds.TorusQuotient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.ExistUnique

namespace OAI

/-! Constant-coefficient axial parallel equation in lifted variables. -/

set_option autoImplicit false

noncomputable section

namespace Yamabe.TorusCap.LowModeAnalysis
open scoped ContDiff
open Yamabe.Manifolds NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem orbit_deriv (A : E →L[ℝ] E) (z : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) z) (A (exp (t • A) z)) t := by
  simpa only [map_zero, add_zero, mul_apply_eq_comp] using
    (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t z)

public theorem axial_transport (A : E →L[ℝ] E) (f : (Fin 3 → ℝ) → E)
    (hd : Differentiable ℝ f)
    (hp : ∀ x v, fderiv ℝ f x v = v 0 • A (f x))
    (x : Fin 3 → ℝ) :
    f x = exp (x 0 • A) (f 0) := by
  let B := x 0 • A
  have h : (fun t : ℝ => f (t • x)) = fun t => exp (t • B) (f 0) := by
    refine ODE_solution_unique_univ (v := fun _ => B) (s := fun _ => Set.univ) (t₀ := 0)
      (fun _ => B.lipschitzWith.lipschitzOnWith) ?_
      (fun t => ⟨orbit_deriv B _ t, Set.mem_univ _⟩)
      (by rw [zero_smul, zero_smul, exp_zero]; rfl)
    intro t
    refine ⟨?_, Set.mem_univ _⟩
    have hline : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    have hchain := (hd _).hasFDerivAt.comp_hasDerivAt t hline
    rw [hp] at hchain
    exact hchain
  simpa only [one_smul] using congrFun h 1

public theorem axial_exists (A : E →L[ℝ] E) (z : E) (hz : exp A z = z) :
    ∃ f : Tor3 → E, f 0 = z ∧ ContDiff ℝ ∞ (f ∘ torusQuotient) ∧
      ∀ x v, fderiv ℝ (f ∘ torusQuotient) x v = v 0 • A (f (torusQuotient x)) := by
  have hp : Function.Periodic (fun t : ℝ => exp (t • A) z) 1 := by
    intro t
    dsimp
    have hb (B : E →L[ℝ] E) : B ∈ Metric.eball 0 (expSeries ℝ (E →L[ℝ] E)).radius := by
      rw [expSeries_radius_eq_top]
      exact edist_lt_top _ _
    rw [add_smul, one_smul, exp_add_of_commute_of_mem_ball ((Commute.refl A).smul_left t)
      (hb _) (hb _),
      mul_apply_eq_comp, hz]
  let f : Tor3 → E := fun y => hp.lift (y 0)
  let p : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let u := fun t : ℝ => exp (t • A) z
  have hf : f ∘ torusQuotient = u ∘ p := funext fun x => hp.lift_coe _
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa [u] using congrFun hf 0
  · rw [hf]
    have he : ContDiff ℝ ∞ (fun B : E →L[ℝ] E => exp B) :=
      AnalyticOnNhd.contDiff fun B _ => exp_analytic B
    exact (he.comp (p.contDiff.smul contDiff_const)).clm_apply contDiff_const
  · intro x v
    change fderiv ℝ _ x v = _ • A ((f ∘ torusQuotient) x)
    rw [hf]
    have hd := (orbit_deriv A z (p x)).hasFDerivAt.comp x p.hasFDerivAt
    rw [hd.fderiv]
    rfl

end Yamabe.TorusCap.LowModeAnalysis

end

end OAI
