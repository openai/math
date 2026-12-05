module

public import OAI.Yamabe.Monopole.OrbitDistancesDef
public import OAI.Yamabe.Monopole.ChiralActionLie
import OAI.Yamabe.Monopole.OrbitMetric
import OAI.Yamabe.Monopole.OrbitGauge
import OAI.Yamabe.Monopole.OrbitRepresentatives
import OAI.Yamabe.Monopole.NormalTubeProjection

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public section
namespace Yamabe.Localization.InitialSolution.Exact

open Monopole
open SpinGaugeGroup (pos rot adGauge)
open CalibratedOrbit (regularOrbit)
open scoped RealInnerProductSpace NormedInstances

variable {v w : Spinor} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4}

/-- A rotate of the regular spinor. -/
def RegularSpinor (v : Spinor) : Prop :=
  ∃ k : SpinGaugeGroup, pos k regularOrbit.v = v

/-- NormalToGaugeOrbit to the gauge orbit. -/
def NormalToGaugeOrbit (v w : Spinor) : Prop :=
  ∀ ξ, ⟪Spinor.act ξ v, w⟫ = 0

lemma pos_mul (g h : SpinGaugeGroup) (v : Spinor) :
    pos (g * h) v = pos g (pos h v) := by rw [map_mul]; rfl

lemma pos_one (v : Spinor) : pos 1 v = v := by rw [map_one]; rfl

lemma RegularSpinor.rotate (h : RegularSpinor v) (g : SpinGaugeGroup) : RegularSpinor (pos g v) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨g * k, pos_mul ..⟩

lemma RegularSpinor.norm (h : RegularSpinor v) : ‖v‖ = 1 := by
  obtain ⟨_, rfl⟩ := h
  rw [SpinGaugeGroup.norm_pos, regularOrbit.norm_v]

lemma RegularSpinor.free (h : RegularSpinor v) {g : SpinGaugeGroup} (rg : rot g = 1)
    (fix : pos g v = v) : g = 1 := by
  obtain ⟨k, rfl⟩ := h
  have rot' : rot (k⁻¹ * (g * k)) = 1 := by simp [rg]
  have fix' : pos (k⁻¹ * (g * k)) regularOrbit.v = regularOrbit.v := by
    rw [pos_mul, pos_mul, fix, ← pos_mul, inv_mul_cancel, pos_one]
  rw [← SpinGaugeGroup.gauge_vert_of_rot_eq_one rot', SpinGaugeGroup.pos_gauge] at fix'
  have key : k⁻¹ * (g * k) = 1 := by
    rw [← SpinGaugeGroup.gauge_vert_of_rot_eq_one rot', CalibratedOrbit.reg_free _ fix', map_one]
  exact mul_right_cancel ((inv_mul_eq_one.mp key).symm.trans (one_mul k).symm)

lemma RegularSpinor.injects (h : RegularSpinor v) {g k : SpinGaugeGroup} (r : rot g = rot k)
    (e : pos g v = pos k v) : g = k := by
  apply inv_mul_eq_one.mp
  apply h.free
  · rw [map_mul, map_inv, r, inv_mul_cancel]
  · rw [pos_mul, ← e, ← pos_mul, inv_mul_cancel, pos_one]

lemma RegularSpinor.act_ne (h : RegularSpinor v) (ξ : GaugeAlgebra) (e : Spinor.act ξ v = 0) :
    ξ = 0 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨ξ, rfl⟩ := (adGauge k).surjective ξ
  have e' : Spinor.act ξ regularOrbit.v = 0 := by
    apply (pos k).injective
    rw [map_zero, ← SpinGaugeGroup.act_pos, e]
  rw [CalibratedOrbit.reg_act_zero ξ e', map_zero]

lemma RegularSpinor.injective_act (h : RegularSpinor v) : Function.Injective (Spinor.act.flip v) := by
  intro ξ η e
  rw [← sub_eq_zero, ← map_sub] at e
  exact sub_eq_zero.mp (h.act_ne _ e)

private lemma exists_rot (h : a.distRegularOrbit θ v = 0) :
    ∃ k : SpinGaugeGroup, pos k regularOrbit.v = v ∧ rot k = rot (a.lift θ) := by
  obtain ⟨g, hg⟩ := regularOrbit.mem_orbit_gauge.mp (Spinor.distRegularOrbit_eq_zero.mp h)
  use a.lift θ * SpinGaugeGroup.gauge g
  rw [pos_mul, SpinGaugeGroup.pos_gauge, hg, ← pos_mul, mul_inv_cancel, pos_one]
  simp

lemma regularSpinor (h : a.distRegularOrbit θ v = 0) : RegularSpinor v := by
  obtain ⟨k, hk, -⟩ := exists_rot h
  exact ⟨k, hk⟩

lemma exists_match (hv : a.distRegularOrbit θ v = 0) (hw : a.distRegularOrbit θ w = 0) :
    ∃ g, rot g = 1 ∧ pos g v = w := by
  obtain ⟨k, rfl, rk⟩ := exists_rot hv
  obtain ⟨g, rfl, rg⟩ := exists_rot hw
  refine ⟨g * k⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv, rk, rg, mul_inv_cancel]
  · rw [← pos_mul, inv_mul_cancel_right]

lemma NormalToGaugeOrbit.smul (h : NormalToGaugeOrbit v w) (t : ℝ) : NormalToGaugeOrbit v
    (t • w) := by
  intro ξ
  rw [real_inner_smul_right, h, mul_zero]

lemma NormalToGaugeOrbit.rotate (h : NormalToGaugeOrbit v w) (k : SpinGaugeGroup) :
    NormalToGaugeOrbit (pos k v) (pos k w) := by
  intro ξ
  obtain ⟨ξ, rfl⟩ := (adGauge k).surjective ξ
  rw [SpinGaugeGroup.act_pos, SpinGaugeGroup.inner_pos, h]

/-- NormalToGaugeOrbit segments near a royal point: both distances are exactly Euclidean.
Uniform over rotates by construction. -/
lemma normal_tube (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ r : ℝ, 0 < r ∧ ∀ {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4} {v w},
      a.distRegularOrbit θ v = 0 → NormalToGaugeOrbit v w → ‖w‖ < r →
      a.distRegularOrbit θ (v + w) = ‖w‖ ∧ a.distCalibratedOrbits θ (v + w) = ‖w‖ := by
  obtain ⟨r, hr, ht⟩ := CalibratedOrbit.exists_normal
  obtain ⟨s, hs, hall⟩ := Spinor.distRegularOrbit_eq_distCalibratedOrbits_small
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro a θ v w hv hn h
  obtain ⟨hr', hs'⟩ := lt_min_iff.mp h
  let k := (a.lift θ)⁻¹
  have e : Spinor.distRegularOrbit (pos k (v + w)) = ‖w‖ := by
    rw [map_add]
    exact (ht regularOrbit (pos k v) (pos k w) (Spinor.distRegularOrbit_eq_zero.mp hv)
      (hn.rotate k) (by rwa [SpinGaugeGroup.norm_pos])).1.trans (SpinGaugeGroup.norm_pos ..)
  exact ⟨e, (hall _ (e.le.trans hs'.le)).symm.trans e⟩

end Yamabe.Localization.InitialSolution.Exact

end

end OAI
