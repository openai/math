module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Primitive
public import OAI.NumberTheory.Transcendence.Shared.SL2
public import OAI.NumberTheory.Transcendence.Arcs.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# SL and Radius actions

Linear deformations preserve the local power-map chart condition by
lifting to homeomorphisms. For SL, we lift a neighborhood of the identity
then use connectedness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Curves (πpath)
open Topology Filter Set
open OAI.NumberTheory.Transcendence.SL2

namespace Deform

private def rootMove (g : G) (k : ℕ) (z : ℂ) :=
  z * (act g (z ^ k) / z ^ k) ^ (k⁻¹ : ℂ)

variable {g : G} {k : ℕ}

@[simp] private lemma rootMove_zero : rootMove g k 0 = 0 := by simp [rootMove]

private lemma rootMove_pow (hk : 0 < k) (z : ℂ) :
    (rootMove g k z) ^ k = act g (z ^ k) := by
  by_cases h : z = 0
  · simp [h, hk.ne']
  rw [rootMove, mul_pow, Complex.cpow_nat_inv_pow _ hk.ne',
    mul_div_cancel₀ _ (pow_ne_zero _ h)]

private def Slit (g : G) := ∀ z ≠ 0, act g z / z ∈ Complex.slitPlane

private lemma rootMove_inv (h : Slit g) (hk : 0 < k) (z : ℂ) :
    rootMove g⁻¹ k (rootMove g k z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [rootMove, rootMove_pow hk, act_inv_act, ← inv_div,
    Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi (h _ (pow_ne_zero _ hz))),
    rootMove, mul_inv_cancel_right₀]
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (h _ (pow_ne_zero _ hz)))]
  exact Complex.exp_ne_zero _

private lemma rootMove_cont (h : Slit g) (hk : 0 < k) : Continuous (rootMove g k) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have hc : Continuous (fun w => ‖rootMove g k w‖) := by
      have he (w : ℂ) : ‖rootMove g k w‖ = ‖act g (w ^ k)‖ ^ (k⁻¹ : ℝ) := by
        rw [← rootMove_pow hk, norm_pow, Real.pow_rpow_inv_natCast (norm_nonneg _) hk.ne']
      simp_rw [he]
      exact ((act g).continuous.comp (continuous_id.pow _)).norm.rpow_const
        (fun _ => .inr (by positivity))
    rw [ContinuousAt, rootMove_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa using hc.tendsto 0
  · have hp : ContinuousAt (fun x => x ^ k) z := continuousAt_id.pow _
    exact continuousAt_id.mul
      ((((act g).continuous.continuousAt.comp hp).div hp (pow_ne_zero _ hz)).cpow
        continuousAt_const (h _ (pow_ne_zero _ hz)))

lemma lift_sl (g : G) (hk : 0 < k) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z, (e z) ^ k = act g (z ^ k) := by
  let P (g : G) := ∃ e : ℂ ≃ₜ ℂ, ∀ z, (e z) ^ k = act g (z ^ k)
  have mul : ∀ a b, P a → P b → P (a * b) := by
    rintro a b ⟨e,he⟩ ⟨f,hf⟩
    exact ⟨f.trans e, fun z => by rw [Homeomorph.trans_apply, he, hf, act_mul_apply]⟩
  have slit : ∀ᶠ a in 𝓝 (1:G), Slit a := by
    filter_upwards [continuous_act.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ one_pos)] with a ha
    intro z hz
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm, div_sub_one hz, norm_div, div_lt_one (norm_pos_iff.mpr hz)]
    have hnorm : ‖act a - act 1‖ < 1 := by rwa [← dist_eq_norm]
    simpa using ((act a - act 1).le_opNorm z).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) hnorm)
  have near : ∀ᶠ a in 𝓝 (1:G), P a := by
    filter_upwards [slit, continuousAt_inv.tendsto.eventually (by simpa using slit)]
      with a ha ha'
    exact ⟨{
      toFun := rootMove a k
      invFun := rootMove a⁻¹ k
      left_inv := rootMove_inv ha hk
      right_inv := fun z => by simpa using rootMove_inv ha' hk z
      continuous_toFun := rootMove_cont ha hk
      continuous_invFun := rootMove_cont ha' hk
    }, rootMove_pow hk⟩
  have hc : IsClopen {a | P a} := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro a ha
      have : ∀ᶠ b in 𝓝 a, P (a / b) :=
        (continuousAt_const.div' continuousAt_id).tendsto.eventually (by simpa using near)
      filter_upwards [this] with b hb
      exact fun h => ha (show P a by simpa using mul _ _ hb h)
    · rw [isOpen_iff_mem_nhds]
      intro a ha
      have : ∀ᶠ b in 𝓝 a, P (b / a) :=
        (continuousAt_id.div' continuousAt_const).tendsto.eventually (by simpa using near)
      filter_upwards [this] with b hb
      exact show P b by simpa using mul _ _ hb ha
  change g ∈ {a | P a}
  rw [hc.eq_univ ⟨1,near.self_of_nhds⟩]
  trivial

lemma lift_radius (r : Radius) (hk : 0 < k) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z, (e z) ^ k = (r : ℝ) • (z ^ k) := by
  let a : ℂ := ↑((r : ℝ) ^ (k⁻¹ : ℝ))
  have ha : a ^ k = (r : ℝ) := by
    rw [show a = _ from rfl, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow r.prop.le hk.ne']
  have hne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos r.prop _).ne'
  refine ⟨Homeomorph.mulLeft₀ a hne, fun z => ?_⟩
  change (a * z) ^ k = _
  rw [mul_pow,ha,Complex.real_smul]

end Deform

variable {B : Profile}

lemma Centered.deform {c : Cocycle B.X ℂ} {x e} (h : Centered B c x e)
    (A : ℂ →+ ℂ) (w : ℂ ≃ₜ ℂ) (hw : ∀ z, (w z) ^ B.k x = A (z ^ B.k x)) :
    Centered B (c.map A) x (e.trans w.toOpenPartialHomeomorph) := by
  refine ⟨⟨h.mem, trivial⟩, ?_, ?_⟩
  · change w (e x) = _
    by_contra hn
    have := pow_ne_zero (B.k x) hn
    rw [hw, h.zero, zero_pow (B.k_pos x).ne', map_zero] at this
    contradiction
  · apply ((h.prim.map A).mono inter_subset_left).congr
    exact fun y _ => (hw _).symm

lemma IsForm.sl {c : Cocycle B.X ℂ} (h : IsForm B c) (g : G) :
    IsForm B (c.map (act g)) := by
  intro x
  obtain ⟨e,he⟩ := h x
  obtain ⟨w,hw⟩ := Deform.lift_sl g (B.k_pos x)
  exact ⟨_, he.deform (act g).toLinearMap.toAddMonoidHom w hw⟩

lemma IsForm.radius {c : Cocycle B.X ℂ} (h : IsForm B c) (r : Radius) :
    IsForm B ((r : ℝ) • c) := by
  intro x
  obtain ⟨e,he⟩ := h x
  obtain ⟨w,hw⟩ := Deform.lift_radius r (B.k_pos x)
  exact ⟨_, he.deform ((r : ℝ) • AddMonoidHom.id ℂ) w hw⟩

namespace Raw

instance : MulAction G (Raw B) where
  smul g α := ⟨_, α.isForm.sl g⟩
  one_smul α := by
    ext x y p
    change act 1 (α.c.ev p) = _
    simp
  mul_smul g h α := by
    ext x y p
    exact act_mul_apply g h (α.c.ev p)

instance : MulAction Radius (Raw B) where
  smul r α := ⟨_, α.isForm.radius r⟩
  one_smul α := Raw.ext (one_smul ℝ α.c)
  mul_smul r s α := Raw.ext (mul_smul (r : ℝ) (s : ℝ) α.c)

instance : SMulCommClass G (Remark B) (Raw B) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass Radius (Remark B) (Raw B) := ⟨fun _ _ _ => rfl⟩

instance : SMulCommClass G Radius (Raw B) where
  smul_comm g r α := by
    ext x y p
    exact (act g).map_smul (r : ℝ) (α.c.ev p)

instance : SMulCommClass (Remark B) G (Raw B) := .symm ..
instance : SMulCommClass (Remark B) Radius (Raw B) := .symm ..
instance : SMulCommClass Radius G (Raw B) := .symm ..

variable (α : Raw B) (g : G) (r : Radius)

@[simp] lemma sl_c : (g • α).c = α.c.map (act g) := rfl
@[simp] lemma radius_c : (r • α).c = (r : ℝ) • α.c := rfl
@[simp] lemma period_sl : (g • α).period = α.period.map (act g) := rfl
@[simp] lemma period_radius : (r • α).period = (r : ℝ) • α.period := rfl

end Raw

end OAI.NumberTheory.Transcendence.Arcs.Surface
