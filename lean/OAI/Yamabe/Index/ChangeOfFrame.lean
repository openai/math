module

public import OAI.Yamabe.Index.SquareCriterion
import OAI.Yamabe.Index.SymmetryOperators
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# From framed coordinates to bundle gauges and patterns

A frame of B away from a point lets us transfer gauges and patterns,
supported away from that point, from trivial coordinates to B.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Quaternion Yamabe.NormedInstances

public noncomputable section

open Filter Topology

variable {X : Type}

/-- Make a combined gauge from coordinates. -/
def twist (f : X → SpinGaugeGroup) : (X → GaugeGroup) →* (X → SpinGaugeGroup) where
  toFun g x := f x * SpinGaugeGroup.gauge (g x) * (f x)⁻¹
  map_one' := by funext x; simp
  map_mul' _ _ := by funext x; simp [mul_assoc]

lemma twist_apply (f : X → SpinGaugeGroup) (g) (x) :
    twist f g x = f x * SpinGaugeGroup.gauge (g x) * (f x)⁻¹ := by rfl

/-- Gauge coordinates in a frame. -/
def untwist (f u : X → SpinGaugeGroup) (x : X) : GaugeGroup :=
  SpinGaugeGroup.vert ((f x)⁻¹ * u x * f x)

section Gauge

variable [TopologicalSpace X] {z : X} {f u : X → SpinGaugeGroup} {g : X → GaugeGroup}

lemma twist_ev (f : X → SpinGaugeGroup) (hg : g =ᶠ[𝓝 z] 1) : twist f g =ᶠ[𝓝 z] 1 := by
  filter_upwards [hg] with x hx
  simp [twist_apply, hx]

lemma untwist_ev (f : X → SpinGaugeGroup) (hu : u =ᶠ[𝓝 z] 1) : untwist f u =ᶠ[𝓝 z] 1 := by
  filter_upwards [hu] with x hx
  simp [untwist, hx]

variable [Space X] {B : Bundle X SpinGaugeGroup}

lemma twist_untwist (f : X → SpinGaugeGroup) (hu : B.Gauge B ⊤ u) : twist f (untwist f u) = u := by
  funext x
  rw [twist_apply, untwist, SpinGaugeGroup.gauge_vert_of_rot_eq_one]
  · simp [mul_assoc]
  · simp [hu.rotationBundle]

lemma smoothAt_untwist (hf : B.SmoothFrameAt ⊤ f z) (hu : B.Gauge B ⊤ u) : SmoothAt ⊤
    (untwist f u) z :=
  SpinGaugeGroup.smooth_vert.comp_smoothAt (hu.smoothBundleMap.smoothBundleMapAt.coord hf hf)

variable [T1Space X]

lemma gauge_twist (hf : B.SmoothFrameOn ⊤ f {z}ᶜ) (hg : Smooth ⊤ g) (he : g =ᶠ[𝓝 z] 1) :
    B.Gauge B ⊤ (twist f g) := by
  refine ⟨fun x => ?_, fun x => by simp [twist_apply]⟩
  obtain rfl | h := eq_or_ne x z
  · exact Bundle.smoothBundleMapAt_one.congr_of_eventuallyEq (twist_ev f he)
  · have ha := hf.smoothFrameAt (compl_singleton_mem_nhds h)
    exact (ha.mul (SpinGaugeGroup.gauge.smooth.comp_smoothAt (hg x))).mul_inv ha

lemma smooth_untwist (hf : B.SmoothFrameOn ⊤ f {z}ᶜ) (hu : B.Gauge B ⊤ u) (he : u =ᶠ[𝓝 z] 1) :
    Smooth ⊤ (untwist f u) := by
  intro x
  obtain rfl | h := eq_or_ne x z
  · exact smoothAt_const.congr_of_eventuallyEq (untwist_ev f he)
  · exact smoothAt_untwist (hf.smoothFrameAt (compl_singleton_mem_nhds h)) hu

end Gauge

def conjugateAction (k : SpinGaugeGroup) : SymbolAction →* SymbolAction where
  toFun p := fiberAction k * p * fiberAction k⁻¹
  map_one' := by rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
  map_mul' p q := by
    have h : fiberAction k⁻¹ * fiberAction k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    symm
    rw [mul_assoc, ← mul_assoc (fiberAction k⁻¹), ← mul_assoc (fiberAction k⁻¹), h, one_mul]
    simp only [mul_assoc]

private lemma conjugateAction_fst (k : SpinGaugeGroup) (p : SymbolAction) :
    (conjugateAction k p).1 = ((SpinGaugeGroup.adGauge k).arrowCongr (SpinGaugeGroup.adGauge k)) p.1 := by
  change (SpinGaugeGroup.adGauge k).toContinuousLinearMap * p.1 *
    (SpinGaugeGroup.adGauge k⁻¹).toContinuousLinearMap = _
  rw [map_inv]
  rfl

private lemma conjugateAction_snd (k : SpinGaugeGroup) (p : SymbolAction) :
    (conjugateAction k p).2 = ((SpinGaugeGroup.pos k).arrowCongr (SpinGaugeGroup.pos k)) p.2 := by
  change (SpinGaugeGroup.pos k).toContinuousLinearMap * p.2 *
    (SpinGaugeGroup.pos k⁻¹).toContinuousLinearMap = _
  rw [map_inv]
  rfl

/-- Transfer patterns from framed coordinates to bundle reference coordinates. -/
def frameConjugation (f : X → SpinGaugeGroup) : (X → SymbolAction) →* (X → SymbolAction) where
  toFun p x := conjugateAction (f x) (p x)
  map_one' := funext fun _ => map_one (conjugateAction _)
  map_mul' p q := funext fun x => map_mul (conjugateAction _) (p x) (q x)

lemma frameConjugation_sectionAction (f : X → SpinGaugeGroup) (g : X → GaugeGroup) :
    frameConjugation f (sectionAction (SpinGaugeGroup.gauge ∘ g)) = sectionAction (twist f g) := by
  funext x
  change fiberAction (f x) * fiberAction (SpinGaugeGroup.gauge (g x)) * fiberAction (f x)⁻¹ =
    fiberAction (f x * SpinGaugeGroup.gauge (g x) * (f x)⁻¹)
  rw [map_mul, map_mul]

variable [TopologicalSpace X] [Space X] [T1Space X] {z : X} {f : X → SpinGaugeGroup} {B : Bundle X SpinGaugeGroup}

/-- Transfer smoothness and commutation; allows a general invariant value near z. -/
lemma isSymbolSymmetry_frameConjugation (hf : B.SmoothFrameOn ⊤ f {z}ᶜ) {p : X → SymbolAction}
    (hp : Smooth ⊤ p) (hc : ∀ x q, Commute (p x).2 (Spinor.scalar q))
    {d : SymbolAction} (hd : ∀ k : SpinGaugeGroup, Commute d (fiberAction k)) (he : p =ᶠ[𝓝 z] fun _ => d) :
    IsSymbolSymmetry B (frameConjugation f p) := by
  have fixed (k) : conjugateAction k d = d := by
    change fiberAction k * d * fiberAction k⁻¹ = d
    rw [← (hd k).eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have ev : frameConjugation f p =ᶠ[𝓝 z] fun _ => d := by
    filter_upwards [he] with y hy
    change conjugateAction (f y) (p y) = d
    rw [hy, fixed]
  refine ⟨fun x => ?_, fun x => ?_, fun x q => ?_⟩
  · obtain rfl | h := eq_or_ne x z
    · have hcst : (B.gaugeAlgebraBundle.hom B.gaugeAlgebraBundle).SmoothSectionAt ⊤ (fun _ => d.1) x := by
        apply Bundle.smoothSectionWithin_const
        intro y
        exact (conjugateAction_fst (B.frame x y) d).symm.trans (congrArg Prod.fst (fixed _))
      exact hcst.congr_of_eventuallyEq (ev.fun_comp Prod.fst)
    · have ha := (hf.smoothFrameAt (compl_singleton_mem_nhds h)).push SpinGaugeGroup.adGauge
      exact ((ha.arrowCongr ha).cle_apply ((hp x).fst)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => conjugateAction_fst (f y) (p y))
  · obtain rfl | h := eq_or_ne x z
    · have hcst : (B.positiveSpinors.hom B.positiveSpinors).SmoothSectionAt ⊤ (fun _ => d.2) x := by
        apply Bundle.smoothSectionWithin_const
        intro y
        exact (conjugateAction_snd (B.frame x y) d).symm.trans (congrArg Prod.snd (fixed _))
      exact hcst.congr_of_eventuallyEq (ev.fun_comp Prod.snd)
    · have ha := (hf.smoothFrameAt (compl_singleton_mem_nhds h)).push SpinGaugeGroup.pos
      exact ((ha.arrowCongr ha).cle_apply ((hp x).snd)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => conjugateAction_snd (f y) (p y))
  · change Commute (conjugateAction (f x) (p x)).2 _
    rw [conjugateAction_snd]
    have h := conj_chiral_commute (f x)⁻¹ (hc x) q
    rw [map_inv] at h
    exact h

end
end Yamabe.Index.GaugeSign

end OAI
