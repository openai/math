module

public import OAI.Yamabe.Surgery.CoframeFamily
public import OAI.Yamabe.Surgery.CoframeLineIdentities
import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Surgery.CalibrationSmoothForms
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Form.Linearity

namespace OAI

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds Filter Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P X Y : Type}
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  {x : X}

variable {G Z : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace Z] [Space Z] [Model Z G]
  {f f' : X → Y} {g : Y → Z}

namespace SurfaceCalibration

lemma pullFamily_flip (f : X → Y) (w : P → Y → SurfaceCalibration F) (p : P) (x : X) :
    pullFamily f (fun p y => (w p y).flip) p x = (pullFamily f w p x).flip :=
  pull_flip ..

lemma pullFamily_signed (f : X → Y) (w : P → Y → SurfaceCalibration F) (s : ℤ) (p : P) (x : X) :
    pullFamily f (fun p y => signed s (w p y)) p x = signed s (pullFamily f w p x) :=
  pull_signed ..

end SurfaceCalibration

variable [Manifolds.RegularModel X ⊤]

namespace SurfaceCalibration

@[simp] lemma pullField_id (w : X → SurfaceCalibration E) : pullField id w = w := by
  funext x; simp [pullField, diff_id]

@[simp] lemma pullFamily_id (w : P → X → SurfaceCalibration E) : pullFamily id w = w :=
  funext fun p => pullField_id (w p)

lemma pullField_congr (hf : f =ᶠ[𝓝 x] f') (w : Y → SurfaceCalibration F) :
    pullField f w x = pullField f' w x := by
  unfold pullField; rw [diff_congr hf, hf.self_of_nhds]

lemma pullFamily_congr (hf : f =ᶠ[𝓝 x] f') (w : P → Y → SurfaceCalibration F) (p : P) :
    pullFamily f w p x = pullFamily f' w p x := pullField_congr hf (w p)

variable [Manifolds.RegularModel Y ⊤] [Manifolds.RegularModel Z ⊤]

lemma pullField_comp (hg : SmoothAt ⊤ g (f x)) (hf : SmoothAt ⊤ f x) (w : Z → SurfaceCalibration G) :
    pullField (g ∘ f) w x = pullField f (pullField g w) x := by
  unfold pullField; rw [diff_comp (hg.of_le le_top) (hf.of_le le_top), pull_comp]; rfl

lemma pullFamily_comp (hg : SmoothAt ⊤ g (f x)) (hf : SmoothAt ⊤ f x)
    (w : P → Z → SurfaceCalibration G) (p : P) :
    pullFamily (g ∘ f) w p x = pullFamily f (pullFamily g w) p x := pullField_comp hg hf (w p)

end SurfaceCalibration

end Yamabe.Surgery

end
end OAI

namespace OAI

/-!
# Regularity of recipes

Locality, smoothness consequences, reparametrization,
and how a presentation determines the recipe.

`.congr` lemmas take germ equalities (new = old).
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds Filter Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P Q X Y : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace Q] [Space Q]
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  {p : P} {x : X}

/-! ## Locality -/

namespace SurfaceCalibration
section

variable {w w' : X → SurfaceCalibration E} {e e' : Form X ℂ 1} {a a' : Form X ℝ 1}

lemma FrameIdentities.rep (h : FrameIdentities w e a x) : (w x).Representable := ⟨_, _, _, _, h.frame⟩

lemma FrameIdentities.g (h : FrameIdentities w e a x) : (w x).metric = complexGram (e x) :=
  congrArg SurfaceCalibration.metric h.frame

lemma FrameIdentities.area (h : FrameIdentities w e a x) : (w x).area = complexArea (e x) :=
  congrArg SurfaceCalibration.area h.frame

variable [Manifolds.RegularModel X ⊤]

lemma weightedTorsion_congr (he : e =ᶠ[𝓝 x] e') (ha : a x = a' x)
    (l : Alternating E ℝ 1) :
    weightedTorsion e a l x = weightedTorsion e' a' l x := by
  rw [weightedTorsion, weightedTorsion, exteriorDerivative_congr he, ha, he.self_of_nhds]

lemma FrameIdentities.congr (h : FrameIdentities w e a x)
    (hw : w' =ᶠ[𝓝 x] w) (he : e' =ᶠ[𝓝 x] e) (ha : a' =ᶠ[𝓝 x] a) :
    FrameIdentities w' e' a' x := by
  constructor
  · rw [hw.self_of_nhds]; exact h.weight_pos
  · rw [hw.self_of_nhds, h.logDerivative]
    exact congrArg Alternating.of1 (diff_congr (hw.symm.mono fun _ h => by dsimp only; rw [h]))
  · rw [hw.self_of_nhds, exteriorDerivative_congr ha]; exact h.curvature
  · rw [hw.self_of_nhds, weightedTorsion_congr he ha.self_of_nhds, he.self_of_nhds]
    exact h.frame

lemma FrameIdentities.l_eq (h : FrameIdentities w e a x) (h' : FrameIdentities w' e' a' x)
    (hq : ∀ᶠ y in 𝓝 x, (w y).weight = (w' y).weight) : (w x).logDerivative = (w' x).logDerivative := by
  rw [h.logDerivative,h'.logDerivative]
  exact congrArg Alternating.of1 (diff_congr (hq.mono fun _ h => congrArg Real.log h))

lemma FrameIdentities.unique (h : FrameIdentities w e a x) (h' : FrameIdentities w' e' a' x)
    (he : e =ᶠ[𝓝 x] e') (ha : a x = a' x)
    (hq : ∀ᶠ y in 𝓝 x, (w y).weight = (w' y).weight) :
    w x = w' x := by
  calc
    _ = _ := h.frame
    _ = _ := by rw [weightedTorsion_congr he ha, he.self_of_nhds,
      hq.self_of_nhds, h.l_eq h' hq]
    _ = _ := h'.frame.symm

end

variable {w w' : P → X → SurfaceCalibration E} {e e' : P → Form X ℂ 1} {a a' : P → Form X ℝ 1}

lemma LocalFrame.law (h : LocalFrame w e a p x) : FrameIdentities (w p) (e p) (a p) x :=
  h.laws.self_of_nhds

lemma LocalFrame.regular (h : LocalFrame w e a p x) : RegularAt w p x := ⟨_, _, h⟩

lemma RegularAt.rep (h : RegularAt w p x) : (w p x).Representable := by
  obtain ⟨_, _, h⟩ := h
  exact h.law.rep

lemma RegularAt.pos (h : RegularAt w p x) : 0 < (w p x).weight := by
  obtain ⟨_, _, h⟩ := h
  exact h.law.weight_pos

lemma RegularAt.q (h : RegularAt w p x) : SmoothAt ⊤ (fun z : P × X => (w z.1 z.2).weight) (p,x) := by
  obtain ⟨_, _, h⟩ := h
  exact h.smoothWeight

lemma RegularAt.l_eq (h : RegularAt w p x) :
    (w p x).logDerivative = Alternating.of1 (diff (fun y => Real.log (w p y).weight) x) := by
  obtain ⟨_, _, h⟩ := h
  exact h.law.logDerivative

lemma RegularAt.g (h : RegularAt w p x) :
    (((tangentBundle X).hom (tangentBundle X).dual).pull Prod.snd).SmoothSectionAt ⊤
      (fun z : P × X => (w z.1 z.2).metric) (p,x) := by
  obtain ⟨_,_,h⟩ := h
  exact h.smoothFirst.complexGram.congr_of_eventuallyEq (h.laws.mono fun _ hl => hl.g)

lemma RegularAt.area (h : RegularAt w p x) : SmoothFormFamilyAt (fun p x => (w p x).area) p x := by
  obtain ⟨_, _, h⟩ := h
  exact h.smoothFirst.complexArea.congr (h.laws.mono fun _ hl => hl.area)

lemma LocalFrame.reparam {r : Q → P} {q : Q} (h : LocalFrame w e a (r q) x) (hr : SmoothAt ⊤ r q) :
    LocalFrame (fun t => w (r t)) (fun t => e (r t)) (fun t => a (r t)) q x := by
  have hg : SmoothAt ⊤ (fun z : Q × X => (r z.1,z.2)) (q,x) :=
    (hr.comp smoothAt_fst).prodMk smoothAt_snd
  exact ⟨h.smoothWeight.comp_of_eq hg rfl, h.smoothFirst.reparam hr, h.smoothConnection.reparam hr,
    hg.continuousAt.eventually h.laws⟩

lemma RegularAt.reparam {r : Q → P} {q : Q} (h : RegularAt w (r q) x) (hr : SmoothAt ⊤ r q) :
    RegularAt (fun t => w (r t)) q x := by
  obtain ⟨_, _, h⟩ := h
  exact (h.reparam hr).regular

variable [Manifolds.RegularModel X ⊤]

lemma LocalFrame.congr (h : LocalFrame w e a p x)
    (hw : ∀ᶠ z in 𝓝 (p,x), w' z.1 z.2 = w z.1 z.2)
    (he : ∀ᶠ z in 𝓝 (p,x), e' z.1 z.2 = e z.1 z.2)
    (ha : ∀ᶠ z in 𝓝 (p,x), a' z.1 z.2 = a z.1 z.2) :
    LocalFrame w' e' a' p x := by
  refine ⟨h.smoothWeight.congr_of_eventuallyEq (hw.mono fun _ h => congrArg _ h), h.smoothFirst.congr he,
    h.smoothConnection.congr ha, ?_⟩
  filter_upwards [h.laws, hw.eventually_nhds, he.eventually_nhds, ha.eventually_nhds]
    with z hl hw he ha
  have hg : Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact hl.congr (hg.eventually hw) (hg.eventually he) (hg.eventually ha)

lemma LocalFrame.congr_w (h : LocalFrame w e a p x)
    (hw : ∀ᶠ z in 𝓝 (p,x), w' z.1 z.2 = w z.1 z.2) :
    LocalFrame w' e a p x := by
  exact h.congr hw (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)

lemma RegularAt.congr (h : RegularAt w p x)
    (hw : ∀ᶠ z in 𝓝 (p,x), w' z.1 z.2 = w z.1 z.2) : RegularAt w' p x := by
  obtain ⟨_, _, h⟩ := h
  exact (h.congr_w hw).regular

end SurfaceCalibration
end Yamabe.Surgery

end

end OAI
