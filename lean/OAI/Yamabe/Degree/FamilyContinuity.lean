module

public import OAI.Yamabe.Degree.SmoothFamily
public import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace OAI

/-!
# Continuous families of smooth maps

For closure properties, use `SmoothFamilyNear` (continuous family of smooth maps
on a neighborhood). Composition needs a neighborhood hypothesis because
a function that is merely smooth in the variables at a *single parameter*
can fail differentiability at nearby parameters.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace Yamabe.Degree

variable {P Q X Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {f : P → X → Y} {p : P} {x : X}

abbrev SmoothFamilyNear (f : P → X → Y) (p : P) (x : X) : Prop :=
  ∀ᶠ w in 𝓝 (p,x), SmoothFamilyAt f w.1 w.2

namespace SmoothFamilyAt

theorem congr (h : SmoothFamilyAt f p x) {f' : P → X → Y}
    (he : Function.uncurry f =ᶠ[𝓝 (p,x)] Function.uncurry f') :
    SmoothFamilyAt f' p x := by
  have he' : ∀ᶠ w in 𝓝 (p,x), f w.1 =ᶠ[𝓝 w.2] f' w.1 := by
    filter_upwards [he.eventuallyEq_nhds] with w hw
    exact (continuousAt_const.prodMk_nhds continuousAt_id).eventually hw
  refine ⟨h.1.congr_of_eventuallyEq he'.self_of_nhds.symm, h.2.1.congr he, h.2.2.congr ?_⟩
  filter_upwards [he'] with _ hw using hw.fderiv_eq

theorem comp_param {q : Q} {g : Q → P}
    (h : SmoothFamilyAt f (g q) x) (hg : ContinuousAt g q) :
    SmoothFamilyAt (fun t => f (g t)) q x := by
  have hc : ContinuousAt (fun w : Q × X => (g w.1,w.2)) (q,x) :=
    (hg.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  exact ⟨h.1,h.2.1.comp (x := (q,x)) (f := fun w : Q × X => (g w.1,w.2)) hc,h.2.2.comp (x := (q,x)) (f := fun w : Q × X => (g w.1,w.2)) hc⟩

theorem of_contDiffAt {f : Z → X → Y} {z : Z}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (z,x)) :
    SmoothFamilyAt f z x := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun w : Z × X => f w.1)) ((z,x),x) :=
    h.comp ((z,x),x) (f := fun w => (w.1.1,w.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ⟨h.comp x (contDiffAt_const.prodMk contDiffAt_id), h.continuousAt,
    (hh.fderiv (m := ∞) contDiffAt_snd (by simp)).continuousAt⟩

/-- A constant family is continuous. -/
theorem const_param {f : X → Y} (p : P)
    (h : ContDiffAt ℝ ∞ f x) :
    SmoothFamilyAt (fun _ => f) p x :=
  ⟨h,h.continuousAt.comp continuousAt_snd,
    (h.continuousAt_fderiv (by simp)).comp continuousAt_snd⟩

/-- Constant in each fiber, varying in the parameter. -/
theorem const {g : P → Y} (x : X) (hg : ContinuousAt g p) :
    SmoothFamilyAt (fun q _ => g q) p x := by
  refine ⟨contDiffAt_const, hg.comp continuousAt_fst, ?_⟩
  simpa using continuousAt_const

theorem differentiableAt (h : SmoothFamilyAt f p x) : DifferentiableAt ℝ (f p) x :=
  h.1.differentiableAt (by simp)

end SmoothFamilyAt

namespace SmoothFamilyNear

theorem point (h : SmoothFamilyNear f p x) : SmoothFamilyAt f p x :=
  h.self_of_nhds

theorem nearby (h : SmoothFamilyNear f p x) : ∀ᶠ w in 𝓝 (p,x), SmoothFamilyNear f w.1 w.2 :=
  h.eventually_nhds

theorem congr (h : SmoothFamilyNear f p x) {f' : P → X → Y}
    (he : Function.uncurry f =ᶠ[𝓝 (p,x)] Function.uncurry f') :
    SmoothFamilyNear f' p x := by
  filter_upwards [h,he.eventuallyEq_nhds] with w hw hew using hw.congr hew

theorem comp_param {q : Q} {g : Q → P}
    (h : SmoothFamilyNear f (g q) x) (hg : ∀ᶠ r in 𝓝 q, ContinuousAt g r) :
    SmoothFamilyNear (fun t => f (g t)) q x := by
  have hc : ContinuousAt (fun w : Q × X => (g w.1,w.2)) (q,x) :=
    (hg.self_of_nhds.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  filter_upwards [continuousAt_fst.eventually hg,hc.eventually h] with w hw hw'
  exact SmoothFamilyAt.comp_param hw' hw

theorem of_contDiff {f : Z → X → Y} {z : Z}
    (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    SmoothFamilyNear f z x :=
  Eventually.of_forall fun _ => SmoothFamilyAt.of_contDiffAt h.contDiffAt

theorem const_param {f : X → Y} (p : P)
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    SmoothFamilyNear (fun _ => f) p x := by
  filter_upwards [continuousAt_snd.eventually h] with _ hw
  exact SmoothFamilyAt.const_param _ hw

theorem const {g : P → Y} (x : X) (hg : ∀ᶠ q in 𝓝 p, ContinuousAt g q) :
    SmoothFamilyNear (fun q _ => g q) p x := by
  filter_upwards [continuousAt_fst.eventually hg] with _ hw
  exact SmoothFamilyAt.const _ hw

theorem prodMk {g : P → X → Z}
    (hf : SmoothFamilyNear f p x) (hg : SmoothFamilyNear g p x) :
    SmoothFamilyNear (fun q y => (f q y, g q y)) p x := by
  filter_upwards [hf.nearby,hg.nearby] with w hfw hgw
  refine ⟨hfw.point.1.prodMk hgw.point.1, hfw.point.2.1.prodMk_nhds hgw.point.2.1, ?_⟩
  refine ContinuousAt.congr ((ContinuousLinearMap.prodL ℝ).continuous.continuousAt.comp
    (hfw.point.2.2.prodMk_nhds hgw.point.2.2)) ?_
  filter_upwards [hfw,hgw] with u hu hu'
  exact (hu.differentiableAt.hasFDerivAt.prodMk hu'.differentiableAt.hasFDerivAt).fderiv.symm

theorem comp {g : P → Y → Z} (hg : SmoothFamilyNear g p (f p x)) (hf : SmoothFamilyNear f p x) :
    SmoothFamilyNear (fun q y => g q (f q y)) p x := by
  let m (w : P × X) := (w.1, f w.1 w.2)
  have hm : ContinuousAt m (p,x) := continuousAt_fst.prodMk_nhds hf.point.2.1
  filter_upwards [hf.nearby,hm.eventually hg.nearby] with w hfw hgw
  have hw : ContinuousAt m w := continuousAt_fst.prodMk_nhds hfw.point.2.1
  refine ⟨hgw.point.1.comp w.2 (f := f w.1) hfw.point.1, hgw.point.2.1.comp (x := w) (f := m) hw, ?_⟩
  refine ((hgw.point.2.2.comp (x := w) (f := m) hw).clm_comp hfw.point.2.2).congr ?_
  filter_upwards [hfw,hw.eventually hgw] with u hu hu'
  exact (hu'.differentiableAt.hasFDerivAt.comp u.2 (f := f u.1) hu.differentiableAt.hasFDerivAt).fderiv.symm

theorem post {g : Y → Z} (hf : SmoothFamilyNear f p x) (hg : ContDiff ℝ ∞ g) :
    SmoothFamilyNear (fun q y => g (f q y)) p x :=
  (const_param p (Eventually.of_forall fun _ => hg.contDiffAt)).comp hf

end SmoothFamilyNear

end Yamabe.Degree

end

end OAI
