module
public import OAI.Yamabe.Clutching.AffineHomotopy
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.DiscreteSubset

namespace OAI

noncomputable section

namespace Yamabe.Clutching.Hopf
open Quaternion Filter ContinuousMap
open scoped Topology Quaternion unitInterval

@[expose] public def Regular (f : ℍ → ℍ) : Prop :=
  ∀ x, f x = 0 → ∃ A : ℍ →L[ℝ] ℍ, Function.Injective A ∧ HasFDerivAt f A x

/-- Divide out the linear model of a simple zero.
Noncommutativity is harmless as long as we process the zeros successively. -/
private theorem peel {f : ℍ → ℍ} (cf : Continuous f) (hf : Regular f)
    {p : ℍ} (hp : f p = 0) :
    ∃ (A : ℍ →L[ℝ] ℍ) (g : ℍ → ℍ), Function.Injective A ∧ Continuous g ∧ Regular g ∧
      g p = 1 ∧ ∀ x, f x = g x * A (x - p) := by
  obtain ⟨A, hi, d⟩ := hf p hp
  let a (x : ℍ) := A (x - p)
  let g (x) := (f x - a x) / a x + 1
  have ap : a p = 0 := by simp [a]
  have anz {x} (h : x ≠ p) : a x ≠ 0 :=
    (map_ne_zero_iff A hi).mpr (sub_ne_zero.mpr h)
  have gp : g p = 1 := by simp [g, ap]
  have eq (x) : f x = g x * a x := by
    by_cases h : x = p
    · rw [h, hp, ap, mul_zero]
    · dsimp only [g]
      rw [add_mul, div_mul_cancel₀ _ (anz h), one_mul, sub_add_cancel]
  have da : Differentiable ℝ a :=
    A.differentiable.comp (differentiable_id.sub_const p)
  refine ⟨A, g, hi, ?_, ?_, gp, eq⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x = p
    · subst x
      let e := (LinearEquiv.ofBijective A.toLinearMap
        ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
      have h : (fun x => f x - a x) =o[𝓝 p] a := by
        have h₀ := d.isLittleO
        simp only [hp, sub_zero] at h₀
        exact h₀.trans_isBigO (e.isBigO_comp_rev _ _)
      rw [ContinuousAt, gp, ← zero_add (1 : ℍ)]
      exact h.tendsto_div_nhds_zero.add_const 1
    · have ca := (da x).continuousAt
      exact ((cf.continuousAt.sub ca).div ca (anz h)).add continuousAt_const
  · intro x hz
    have h : x ≠ p := by
      intro he
      rw [he, gp] at hz
      exact one_ne_zero hz
    have hzero : f x = 0 := by rw [eq, hz, zero_mul]
    obtain ⟨B, bi, db⟩ := hf x hzero
    have db' := db.mul' ((da x).inv (anz h)).hasFDerivAt
    rw [hzero, zero_smul, zero_add] at db'
    refine ⟨_, ?_, db'.congr_of_eventuallyEq ?_⟩
    · intro v w e
      change B v * (a x)⁻¹ = B w * (a x)⁻¹ at e
      exact bi (mul_right_cancel₀ (inv_ne_zero (anz h)) e)
    · filter_upwards [eventually_ne_nhds h] with y hy
      change g y = f y * (a y)⁻¹
      rw [eq, mul_inv_cancel_right₀ (anz hy)]

open Set

private def zeros (f : ℍ → ℍ) := {x | ‖x‖ ≤ 1 ∧ f x = 0}

private theorem zeros_finite {f : ℍ → ℍ} (cf : Continuous f) (hf : Regular f) :
    (zeros f).Finite := by
  have hc : IsCompact (zeros f) := by
    have : zeros f = Metric.closedBall 0 1 ∩ {x | f x = 0} := by
      ext
      simp [zeros]
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_eq cf continuous_const)
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  obtain ⟨A, g, hi, cg, _, gp, eq⟩ := peel cf hf hp.2
  refine ⟨{x | g x ≠ 0}, isOpen_ne_fun cg continuous_const, ?_⟩
  ext x
  change (g x ≠ 0 ∧ x ∈ zeros f) ↔ x = p
  constructor
  · rintro ⟨nz, -, hx⟩
    rw [eq, mul_eq_zero] at hx
    exact sub_eq_zero.mp ((map_eq_zero_iff A hi).mp (hx.resolve_left nz))
  · rintro rfl
    exact ⟨by rw [gp]; exact one_ne_zero, hp⟩

public theorem power_regular {f : ℍ → ℍ} (cf : Continuous f) (hf : Regular f)
    (nz : ∀ x : S, f x ≠ 0) : HomotopicToPower (fun x => f x) := by
  induction f using (measure (fun f => (zeros f).ncard)).wf.induction with
  | h f ih =>
    by_cases h : ∀ x, ‖x‖ ≤ 1 → f x ≠ 0
    · refine (HomotopicToPower.const (h 0 (by simp))).deform
        (fun p => f ((1 - (p.1 : ℝ)) • (p.2 : ℍ))) (by fun_prop) (by simp) (by simp) ?_
      rintro ⟨t,x⟩
      apply h
      change ‖(1 - (t : ℝ)) • (x : ℍ)‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), norm_S, mul_one]
      exact sub_le_self _ t.2.1
    push Not at h
    obtain ⟨p, hp, hp'⟩ := h
    obtain ⟨A, g, hi, cg, hg, gp, eq⟩ := peel cf hf hp'
    have hp'' : ‖p‖ < 1 := lt_of_le_of_ne hp fun e =>
      nz ⟨p, mem_sphere_zero_iff_norm.mpr e⟩ hp'
    have zg (x) (hx : g x = 0) : f x = 0 := by rw [eq, hx, zero_mul]
    have sub : zeros g ⊂ zeros f := by
      refine ⟨fun x hx => ⟨hx.1, zg _ hx.2⟩, fun he => ?_⟩
      exact one_ne_zero (gp.symm.trans (he (show p ∈ zeros f from ⟨hp, hp'⟩)).2)
    have small := ncard_lt_ncard sub (zeros_finite cf hf)
    have step := ih g small cg hg (fun x hx => nz x (zg _ hx))
    rw [show (fun x : S => f x) = fun x : S => g x * A (x - p) from funext (fun x => eq x)]
    exact step.mul (HomotopicToPower.affine hi hp'')

end Yamabe.Clutching.Hopf

end

end OAI
