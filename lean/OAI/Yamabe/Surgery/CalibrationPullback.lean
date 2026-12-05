module

public import OAI.Yamabe.Surgery.CalibrationFamilies
public import OAI.Yamabe.Surgery.CalibrationPoint
import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Surgery.CalibrationRegularity
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge
import OAI.Yamabe.Surgery.CoframeWedgePoint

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

namespace SignedCalibration

lemma pullFamily_flip (f : X → Y) (w : P → Y → SignedCalibration F) (p : P) (x : X) :
    pullFamily f (fun p y => (w p y).flip) p x = (pullFamily f w p x).flip :=
  pull_flip ..

lemma pullFamily_signed (f : X → Y) (w : P → Y → SignedCalibration F) (s : ℤ) (p : P) (x : X) :
    pullFamily f (fun p y => signed s (w p y)) p x = signed s (pullFamily f w p x) :=
  pull_signed ..

lemma forgetSign_pullFamily (f : X → Y) (w : P → Y → SignedCalibration F) (p : P) (x : X) :
    (pullFamily f w p x).forgetSign = CalibrationClass.pullFamily f (fun p y => (w p y).forgetSign) p x := rfl

end SignedCalibration

variable [Manifolds.RegularModel X ⊤]

namespace SignedCalibration

@[simp] lemma pullField_id (w : X → SignedCalibration E) : pullField id w = w := by
  funext x; simp [pullField, diff_id]

@[simp] lemma pullFamily_id (w : P → X → SignedCalibration E) : pullFamily id w = w :=
  funext fun p => pullField_id (w p)

lemma pullField_congr (hf : f =ᶠ[𝓝 x] f') (w : Y → SignedCalibration F) :
    pullField f w x = pullField f' w x := by
  unfold pullField; rw [diff_congr hf, hf.self_of_nhds]

lemma pullFamily_congr (hf : f =ᶠ[𝓝 x] f') (w : P → Y → SignedCalibration F) (p : P) :
    pullFamily f w p x = pullFamily f' w p x := pullField_congr hf (w p)

variable [Manifolds.RegularModel Y ⊤] [Manifolds.RegularModel Z ⊤]

lemma pullField_comp (hg : SmoothAt ⊤ g (f x)) (hf : SmoothAt ⊤ f x) (w : Z → SignedCalibration G) :
    pullField (g ∘ f) w x = pullField f (pullField g w) x := by
  unfold pullField; rw [diff_comp (hg.of_le le_top) (hf.of_le le_top), pull_comp]; rfl

lemma pullFamily_comp (hg : SmoothAt ⊤ g (f x)) (hf : SmoothAt ⊤ f x)
    (w : P → Z → SignedCalibration G) (p : P) :
    pullFamily (g ∘ f) w p x = pullFamily f (pullFamily g w) p x := pullField_comp hg hf (w p)

end SignedCalibration

namespace CalibrationClass

@[simp] lemma pullField_id (w : X → CalibrationClass E) : pullField id w = w := by
  funext x; simp [pullField, diff_id]

@[simp] lemma pullFamily_id (w : P → X → CalibrationClass E) : pullFamily id w = w :=
  funext fun p => pullField_id (w p)

lemma pullField_congr (hf : f =ᶠ[𝓝 x] f') (w : Y → CalibrationClass F) :
    pullField f w x = pullField f' w x := by
  unfold pullField; rw [diff_congr hf, hf.self_of_nhds]

lemma pullFamily_congr (hf : f =ᶠ[𝓝 x] f') (w : P → Y → CalibrationClass F) (p : P) :
    pullFamily f w p x = pullFamily f' w p x := pullField_congr hf (w p)

variable [Manifolds.RegularModel Y ⊤] [Manifolds.RegularModel Z ⊤]

lemma pullField_comp (hg : SmoothAt ⊤ g (f x)) (hf : SmoothAt ⊤ f x) (w : Z → CalibrationClass G) :
    pullField (g ∘ f) w x = pullField f (pullField g w) x := by
  unfold pullField; rw [diff_comp (hg.of_le le_top) (hf.of_le le_top), pull_comp]; rfl

lemma pullFamily_comp (hg : SmoothAt ⊤ g (f x)) (hf : SmoothAt ⊤ f x)
    (w : P → Z → CalibrationClass G) (p : P) :
    pullFamily (g ∘ f) w p x = pullFamily f (pullFamily g w) p x := pullField_comp hg hf (w p)

end CalibrationClass
end Yamabe.Surgery

end
end OAI

namespace OAI

/-!
# Pullback along smooth maps

`.pull`: family of spatial maps. `.fpull`: family of objects,
fixed spatial map. These preserve regularity even on singular loci.
For local diffeomorphisms pullback also reflects regularity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
public noncomputable section
namespace Yamabe.Surgery
open Manifolds Filter Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P X Y : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  {p : P} {x : X}

variable [Manifolds.RegularModel X ⊤]

@[jet 1100] lemma SmoothFormFamilyAt.diff {f : P → X → F}
    (hf : SmoothAt ⊤ (fun z : P × X => f z.1 z.2) (p, x)) :
    SmoothFormFamilyAt (fun p x => Alternating.of1 (diff (f p) x)) p x := by
  have h := hf.smoothSectionAt_diff_right (m := ⊤) le_top
  rw [tangentBundle_self] at h
  exact SmoothFormFamilyAt.of1 h

lemma SignedCalibration.RegularAt.l {w : P → X → SignedCalibration E} (h : RegularAt w p x) :
    SmoothFormFamilyAt (fun p x => (w p x).logDerivative) p x :=
  (SmoothFormFamilyAt.diff (f := fun p x => Real.log (w p x).weight) h.logq).congr
    (h.eventually.mono fun _ hr => hr.l_eq)

lemma CalibrationClass.RegularAt.l {w : P → X → CalibrationClass E} (h : RegularAt w p x) :
    SmoothFormFamilyAt (fun p x => (w p x).logDerivative) p x := by
  obtain ⟨_, hv, he⟩ := h
  exact hv.l.congr (he.mono fun _ h => congrArg CalibrationClass.logDerivative h.symm)

variable [Manifolds.RegularModel Y ⊤] {g : P → X → Y} {k : X → Y}

namespace SmoothFormFamilyAt
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {a : P → Form Y V n}

@[jet] lemma pull (ha : SmoothFormFamilyAt a p (g p x))
    (hg : SmoothAt ⊤ (fun z : P × X => g z.1 z.2) (p, x)) :
    SmoothFormFamilyAt (fun p => pullForm (g p) (a p)) p x := by
  let k : P × X → P × Y := fun z => (z.1, g z.1 z.2)
  have hk : SmoothAt ⊤ k (p, x) := smoothAt_fst.prodMk hg
  have hb : (((tangentBundle Y).pull (fun z : P × X => g z.1 z.2)).alternatingTensors 1 n).SmoothSectionWithin ⊤
      (fun z => a z.1 (g z.1 z.2)) Set.univ (p, x) :=
    Bundle.smoothSectionWithin_alternatingTensors_one_iff.mpr (ha.fr.comp_of_eq hk rfl)
  have hc := Bundle.SmoothSectionWithin.alternatingTensors_pull (hg.smoothSectionAt_diff_right (m := ⊤) le_top) hb
  exact fr_iff.mp (Bundle.smoothSectionWithin_alternatingTensors_one_iff.mp hc)

lemma pullFamily (ha : SmoothFormFamilyAt a p (k x)) (hk : SmoothAt ⊤ k x) :
    SmoothFormFamilyAt (fun p => pullForm k (a p)) p x :=
  ha.pull (g := fun _ => k) (hk.comp smoothAt_snd)

end SmoothFormFamilyAt

namespace SignedCalibration
variable {w : P → Y → SignedCalibration F} {e f : P → Form Y ℂ 1} {a : P → Form Y ℝ 1}

private lemma dr_pullFamily_aux {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {b : P → Form Y V n}
    (hb : SmoothFormFamilyAt b p (k x)) (hk : SmoothAt ⊤ k x) :
    exteriorDerivative (Manifolds.pullForm k (b p)) x = (exteriorDerivative (b p) (k x)).pull (diff k x) :=
  exteriorDerivative_pullForm (f := k) (hb.slice.of_le le_top) (hk.of_le le_top)

private lemma weightedTorsion_pullFamily (he : SmoothFormFamilyAt e p (k x))
    (hf : SmoothFormFamilyAt f p (k x))
    (a : Form Y ℝ 1) (l : Alternating F ℝ 1) (hk : SmoothAt ⊤ k x) :
    weightedTorsion (Manifolds.pullForm k (e p)) (Manifolds.pullForm k (f p)) (Manifolds.pullForm k a) (l.pull (diff k x)) x =
      (weightedTorsion (e p) (f p) a l (k x)).pull (diff k x) := by
  let b := fun p y => e p y ⋏ᵢ f p y
  have hβ : (fun x => Manifolds.pullForm k (e p) x ⋏ᵢ Manifolds.pullForm k (f p) x) =
      Manifolds.pullForm k (b p) :=
    funext fun y => (Alternating.pull_wedge ..).symm
  unfold weightedTorsion
  rw [hβ]
  simp only [Alternating.pull_add, Alternating.pull_scalarWedge, pull_smul_complex]
  rw [dr_pullFamily_aux (b := b) (he.complexWedge hf) hk]
  rfl

private lemma LocalFrame.law_pullFamily (h : LocalFrame w e f a p (k x)) (hk : SmoothAt ⊤ k x) :
    FrameIdentities (pullFamily k w p) (Manifolds.pullForm k (e p)) (Manifolds.pullForm k (f p)) (Manifolds.pullForm k (a p)) x := by
  refine ⟨h.law.weight_pos, ?_, ?_, ?_⟩
  · let b := fun y => Real.log (w p y).weight
    have hb : SmoothAt ⊤ b (k x) :=
      h.regular.logq.comp (f := Prod.mk p) (smoothAt_const.prodMk smoothAt_id)
    change (w p (k x)).logDerivative.pull (diff k x) = Alternating.of1 (diff (b ∘ k) x)
    rw [h.law.logDerivative, diff_comp (hb.of_le le_top) (hk.of_le le_top)]
    rfl
  · rw [dr_pullFamily_aux h.smoothConnection hk, h.law.curvature]
    rfl
  · simp only [pullFamily, pullField, q_pull, l_pull]
    rw [weightedTorsion_pullFamily h.smoothFirst h.smoothSecond _ _ hk]
    exact (congrArg (SignedCalibration.pull (diff k x)) h.law.frame).trans (pull_ofFrame ..)

lemma LocalFrame.pull (h : LocalFrame w e f a p (g p x))
    (hg : SmoothAt ⊤ (fun z : P × X => g z.1 z.2) (p, x)) :
    LocalFrame (fun p => pullField (g p) (w p))
      (fun p => Manifolds.pullForm (g p) (e p))
      (fun p => Manifolds.pullForm (g p) (f p))
      (fun p => Manifolds.pullForm (g p) (a p)) p x := by
  have ht : SmoothAt ⊤ (fun z : P × X => (z.1, g z.1 z.2)) (p, x) :=
    smoothAt_fst.prodMk hg
  refine ⟨h.smoothWeight.comp_of_eq ht rfl, h.smoothFirst.pull hg, h.smoothSecond.pull hg, h.smoothConnection.pull hg, ?_⟩
  filter_upwards [ht.continuousAt.eventually h.eventually, hg.eventually] with ⟨t, y⟩ hs hy
  exact hs.law_pullFamily (hy.comp (f := Prod.mk t) (smoothAt_const.prodMk smoothAt_id))

lemma LocalFrame.pullFamily (h : LocalFrame w e f a p (k x)) (hk : SmoothAt ⊤ k x) :
    LocalFrame (pullFamily k w)
      (fun p => Manifolds.pullForm k (e p))
      (fun p => Manifolds.pullForm k (f p))
      (fun p => Manifolds.pullForm k (a p)) p x :=
  h.pull (g := fun _ => k) (hk.comp smoothAt_snd)

lemma RegularAt.pull (h : RegularAt w p (g p x))
    (hg : SmoothAt ⊤ (fun z : P × X => g z.1 z.2) (p, x)) :
    RegularAt (fun p => pullField (g p) (w p)) p x := by
  obtain ⟨_, _, _, h⟩ := h
  exact (h.pull hg).regular

lemma RegularAt.pullFamily (h : RegularAt w p (k x)) (hk : SmoothAt ⊤ k x) : RegularAt
    (pullFamily k w) p x :=
  h.pull (g := fun _ => k) (hk.comp smoothAt_snd)

lemma regular_pullFamily_iff (hk : LocalDiffeomorphismAt ⊤ k x) :
    RegularAt (pullFamily k w) p x ↔ RegularAt w p (k x) := by
  refine ⟨?_, fun h => h.pullFamily hk.smoothAt⟩
  intro h
  obtain ⟨j, hj⟩ := hk
  have h' : RegularAt (pullFamily k w) p (j (k x)) := hj.eq.symm ▸ h
  apply (h'.pullFamily hj.inv_smoothAt).congr
  filter_upwards [continuous_snd.continuousAt.eventually hj.symm.eventually] with z hz
  rw [← pullFamily_comp hz.inv_smoothAt hz.smoothAt, pullFamily_congr (f := k ∘ j) (f' := id) hz.left, pullFamily_id]

end SignedCalibration

namespace CalibrationClass
variable {w : P → Y → CalibrationClass F}

lemma RegularAt.pull (h : RegularAt w p (g p x))
    (hg : SmoothAt ⊤ (fun z : P × X => g z.1 z.2) (p, x)) :
    RegularAt (fun p => pullField (g p) (w p)) p x := by
  obtain ⟨v, hv, he⟩ := h
  have ht : SmoothAt ⊤ (fun z : P × X => (z.1, g z.1 z.2)) (p, x) := smoothAt_fst.prodMk hg
  exact ⟨_, hv.pull hg,
    (ht.continuousAt.eventually he).mono fun z => congrArg (CalibrationClass.pull (diff (g z.1) z.2))⟩

lemma RegularAt.pullFamily (h : RegularAt w p (k x)) (hk : SmoothAt ⊤ k x) : RegularAt
    (pullFamily k w) p x :=
  h.pull (g := fun _ => k) (hk.comp smoothAt_snd)

lemma regular_pullFamily_iff (hk : LocalDiffeomorphismAt ⊤ k x) :
    RegularAt (pullFamily k w) p x ↔ RegularAt w p (k x) := by
  refine ⟨?_, fun h => h.pullFamily hk.smoothAt⟩
  intro h
  obtain ⟨j, hj⟩ := hk
  have h' : RegularAt (pullFamily k w) p (j (k x)) := hj.eq.symm ▸ h
  apply (h'.pullFamily hj.inv_smoothAt).congr
  filter_upwards [continuous_snd.continuousAt.eventually hj.symm.eventually] with z hz
  rw [← pullFamily_comp hz.inv_smoothAt hz.smoothAt, pullFamily_congr (f := k ∘ j) (f' := id) hz.left, pullFamily_id]

end CalibrationClass
end Yamabe.Surgery

end

end OAI
