module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeQ
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Derivatives of regular expansions

Functions admitting convergent q-expansions of some width are holomorphic,
and their expansions differentiate termwise.
See Exponential.ME.Ramanujan for a width-one related calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex Derivative Function.Periodic Filter
open UpperHalfPlane hiding I
open scoped Manifold Topology

namespace MixedTate.Modular.HasQ

variable {h : ℝ} {f : ℍ → ℂ} {c : ℕ → ℂ}

theorem disk (hf : HasQ h f c) (hh : 0 < h) :
    ∃ g : ℂ → ℂ, (∀ z : ℍ, f z = g (qParam h z)) ∧ AnalyticOnNhd ℂ g (Metric.ball 0 1)
      ∧ (∀ n, (taylorSeries 0 g).coeff n = c n) := by
  let g (x : ℂ) := ∑' n, c n * x ^ n
  have hs : ∀ x ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n => c n * (x - 0) ^ n) (g x) := by
    intro x hx
    simp_rw [sub_zero]
    apply Summable.hasSum
    by_cases hx0 : x = 0
    · apply summable_of_ne_finset_zero (s := {0})
      simpa [hx0, pow_eq_zero_iff'] using fun b hb => Or.inr hb
    obtain ⟨z,rfl⟩ : ∃ z : ℍ, qParam h z = x :=
      ⟨⟨_, im_invQParam_pos_of_norm_lt_one hh (by simpa using hx) hx0⟩,
        qParam_right_inv hh.ne' hx0⟩
    exact (hf z).summable
  exact ⟨g, fun z => (hf z).tsum_eq.symm, analyticOnNhd_ball_of_hasSum hs,
    coeff_taylorSeries_of_eventually_hasSum (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) hs)⟩

private theorem q_ball (hh : 0 < h) (z : ℍ) : qParam h z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using norm_qParam_lt_one hh z.im_pos

theorem tendsto (hf : HasQ h f c) (hh : 0 < h) : Tendsto f atImInfty (𝓝 (c 0)) := by
  obtain ⟨g,e,a,eq⟩ := hf.disk hh
  rw [funext e, ← eq, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries]
  exact (a 0 (by simp)).continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)

private theorem q_deriv (h : ℝ) (z : ℂ) :
    HasDerivAt (qParam h) (qParam h z * (2 * Real.pi * I / h)) z := by
  unfold qParam
  simpa using (((hasDerivAt_id' z).const_mul (2 * Real.pi * I)).div_const h).cexp

theorem holo (hf : HasQ h f c) (hh : 0 < h) : MDiff f := by
  obtain ⟨g,e,a,_⟩ := hf.disk hh
  rw [funext e]
  exact fun z => ((a _ (q_ball hh z)).differentiableAt.comp _
    (q_deriv h z).differentiableAt).mdifferentiableAt.comp z (mdifferentiable_coe z)

open PowerSeries in
theorem derivative (hf : HasQ h f c) (hh : 0 < h) :
    HasQ h (D f) (fun n => (n:ℂ)/h * c n) := by
  obtain ⟨g,e,a,eq⟩ := hf.disk hh
  let w := (h:ℂ)⁻¹ • (id * deriv g)
  have cw (n) : (taylorSeries 0 w).coeff n = (n:ℂ)/h * c n := by
    rw [taylorSeries_smul, map_smul, taylorSeries_mul analyticAt_id (a 0 (by simp)).deriv,
      taylorSeries_deriv, taylorSeries_id, map_zero, add_zero]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, eq, smul_eq_mul]
      push_cast
      ring
  have dw : DifferentiableOn ℂ w (Metric.ball 0 1) := fun x hx =>
    ((differentiableAt_id.mul (a x hx).deriv.differentiableAt).const_smul _).differentiableWithinAt
  intro z
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qParam h := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with t ht
    rw [Function.comp_apply, e, ofComplex_apply_of_im_pos ht]
    rfl
  have ew : D f z = w (qParam h z) := by
    rw [normalizedDerivOfComplex, he.deriv_eq,
      ((a _ (q_ball hh z)).differentiableAt.hasDerivAt.comp _ (q_deriv h z)).deriv]
    rw [← div_eq_inv_mul, div_eq_iff two_pi_I_ne_zero]
    simp only [w, Pi.smul_apply, Pi.mul_apply, id_eq, smul_eq_mul]
    ring
  simpa only [cw, sub_zero, ew] using hasSum_taylorSeries dw (q_ball hh z)

end MixedTate.Modular.HasQ

namespace Modularity

variable {f : ℍ → ℂ}

theorem Regular.tendsto (hf : Regular f) : Tendsto f atImInfty (𝓝 (Q 0 f)) := by
  obtain ⟨N,h⟩ := hf
  simpa using h.hasQ.tendsto (Nat.cast_pos.mpr h.pos)

theorem Regular.bdd (hf : Regular f) : IsBoundedAtImInfty f :=
  hf.tendsto.isBigO_one ℝ

theorem Regular.holo (hf : Regular f) : MDiff f := by
  obtain ⟨N,h⟩ := hf
  exact h.hasQ.holo (Nat.cast_pos.mpr h.pos)

theorem Expansion.derivative {N : ℕ} {a} (e : Expansion N f a) :
    Expansion N (D f) (fun r => (r:ℂ) * a r) := by
  apply (Expansion.iff_hasQ e.pos (fun _ h => e.support (mul_ne_zero_iff.mp h).2)).mpr
  simpa using e.hasQ.derivative (Nat.cast_pos.mpr e.pos)

theorem Width.derivative {N : ℕ} (h : Width N f) : Width N (D f) :=
  h.expansion.derivative.width

theorem Regular.derivative (h : Regular f) : Regular (D f) :=
  h.choose_spec.derivative.regular

theorem Regular.Q_D (h : Regular f) (r : ℚ) : Q r (D f) = (r:ℂ) * Q r f :=
  h.choose_spec.expansion.derivative.Q_eq r

namespace Classicality

private theorem exists_op :
    ∃ T : Module.End ℂ (ℍ → ℂ), ∀ f, Regular f → T f = D f := by
  let V := regularAlgebra.toSubmodule
  let T : V →ₗ[ℂ] (ℍ → ℂ) :=
    ⟨⟨fun f => D f.val, fun f g =>
      normalizedDerivOfComplex_add _ _ (Regular.holo f.property) (Regular.holo g.property)⟩,
      fun c f => normalizedDerivOfComplex_smul _ _ (Regular.holo f.property)⟩
  obtain ⟨U,e⟩ := T.exists_extend
  exact ⟨U, fun f h => LinearMap.congr_fun e ⟨f,h⟩⟩

/-- The operator `q d/dq`, extended arbitrarily to functions outside `Regular`. -/
@[no_expose] def diffOp : Module.End ℂ (ℍ → ℂ) := exists_op.choose

end Classicality
open Classicality

theorem Regular.diffOp_eq (h : Regular f) : diffOp f = D f :=
  exists_op.choose_spec f h

theorem Width.diffOp_pow {N : ℕ} (h : Width N f) (n : ℕ) : Width N ((diffOp ^ n) f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih.regular.diffOp_eq]
    exact ih.derivative

theorem Regular.diffOp_pow (h : Regular f) (n : ℕ) : Regular ((diffOp ^ n) f) :=
  (h.choose_spec.diffOp_pow n).regular

theorem Regular.Q_diffOp_pow (h : Regular f) (r : ℚ) (n : ℕ) :
    Q r ((diffOp ^ n) f) = (r:ℂ)^n * Q r f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, (h.diffOp_pow n).diffOp_eq,
      (h.diffOp_pow n).Q_D, ih, pow_succ', mul_assoc]

end Modularity
end OAI.NumberTheory.Transcendence
