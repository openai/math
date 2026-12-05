module

public import OAI.Yamabe.Surgery.CalibrationBasic
public import OAI.Yamabe.Surgery.CalibrationSmoothForms
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Surgery.CoframeWedgeIdentities

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8
public noncomputable section
namespace Yamabe.Surgery
open Manifolds Filter Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P Q X : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace Q] [Space Q]
  [TopologicalSpace X] [Space X] [Model X E]
  {p : P} {x : X}

/-! ## The pointwise FrameIdentities and phase comparison -/

namespace SignedCalibration
section

variable {w w' : X → SignedCalibration E} {e f e' f' : Form X ℂ 1} {a a' : Form X ℝ 1}

lemma FrameIdentities.rep (h : FrameIdentities w e f a x) : (w x).Representable :=
    ⟨_, _, _, _, _, h.frame⟩

lemma FrameIdentities.g (h : FrameIdentities w e f a x) : (w x).metric = complexGram
    (e x) + complexGram (f x) :=
  congrArg SignedCalibration.metric h.frame

lemma FrameIdentities.area (h : FrameIdentities w e f a x) : (w x).area = complexArea
    (e x) + complexArea (f x) :=
  congrArg SignedCalibration.area h.frame

variable [Manifolds.RegularModel X ⊤]

private lemma dr_congr_aux {n : ℕ} {a b : Form X F n} (h : a =ᶠ[𝓝 x] b) :
    exteriorDerivative a x = exteriorDerivative b x :=
  congrArg _ (diff_congr (h.mono fun _ h => congrArg (Alternating.pull _) h))

lemma weightedTorsion_congr (he : e =ᶠ[𝓝 x] e') (hf : f =ᶠ[𝓝 x] f') (ha : a x = a' x)
    (l : Alternating E ℝ 1) :
    weightedTorsion e f a l x = weightedTorsion e' f' a' l x := by
  have hb : (fun y => e y ⋏ᵢ f y) =ᶠ[𝓝 x] (fun y => e' y ⋏ᵢ f' y) := by
    filter_upwards [he, hf] with _ he hf; rw [he, hf]
  simp only [weightedTorsion]
  rw [dr_congr_aux hb, he.self_of_nhds, hf.self_of_nhds, ha]

lemma FrameIdentities.congr (h : FrameIdentities w e f a x)
    (hw : w' =ᶠ[𝓝 x] w) (he : e' =ᶠ[𝓝 x] e) (hf : f' =ᶠ[𝓝 x] f) (ha : a' =ᶠ[𝓝 x] a) :
    FrameIdentities w' e' f' a' x := by
  constructor <;> rw [hw.self_of_nhds]
  · exact h.weight_pos
  · have hq : (fun y => Real.log (w' y).weight) =ᶠ[𝓝 x] (fun y => Real.log (w y).weight) := by
      filter_upwards [hw] with _ he; rw [he]
    rw [diff_congr hq]; exact h.logDerivative
  · rw [dr_congr_aux ha]; exact h.curvature
  · rw [weightedTorsion_congr he hf ha.self_of_nhds, he.self_of_nhds, hf.self_of_nhds]
    exact h.frame

lemma FrameIdentities.l_eq (h : FrameIdentities w e f a x) (h' : FrameIdentities w' e' f' a' x)
    (hq : ∀ᶠ y in 𝓝 x, (w y).weight = (w' y).weight) : (w x).logDerivative = (w' x).logDerivative := by
  rw [h.logDerivative, h'.logDerivative]
  exact congrArg _ (diff_congr (hq.mono fun _ => congrArg Real.log))

lemma FrameIdentities.unique (h : FrameIdentities w e f a x) (h' : FrameIdentities w' e' f' a' x)
    (he : e =ᶠ[𝓝 x] e') (hf : f =ᶠ[𝓝 x] f') (ha : a x = a' x)
    (hq : ∀ᶠ y in 𝓝 x, (w y).weight = (w' y).weight) :
    w x = w' x := by
  calc
    _ = _ := h.frame
    _ = _ := by rw [weightedTorsion_congr he hf ha, he.self_of_nhds, hf.self_of_nhds,
      hq.self_of_nhds, h.l_eq h' hq]
    _ = _ := h'.frame.symm

-- We want identities on FrameIdentities without having to extend smoothness assumptions
-- to nearby points. Postcomposition by a *constant isomorphism* behaves
-- naturally for exterior d even if a derivative falls back to garbage.
private lemma dr_map_cle {n : ℕ} (L : F ≃L[ℝ] F) (a : Form X F n) (x : X) :
    exteriorDerivative (fun y => Alternating.map L.toContinuousLinearMap (a y)) x = Alternating.map L.toContinuousLinearMap (exteriorDerivative a x) := by
  let M : Alternating E F n ≃L[ℝ] Alternating E F n := Alternating.frame 1 L
  let b := fun y => (a y).pull ((tangentBundle X).frame x y).toContinuousLinearMap
  have hd : diff (M ∘ b) x = (M : _ →L[ℝ] _) ∘L diff b x :=
    M.comp_fderivWithin (f := b ∘ inverseCoord x) (uniqueDiffOnLeaves_univ.uniqueDiffWithinLeaf (Set.mem_univ x))
  change ContinuousAlternatingMap.alternatizeUncurryFin (diff (M ∘ b) x) =
    Alternating.map L.toContinuousLinearMap (.alternatizeUncurryFin (diff b x))
  rw [hd]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, M]

open Complex (I)

private lemma weightedTorsion_transport (L : ℂ ≃L[ℝ] ℂ) (s : ℝ)
    (hL : ∀ c, L (I • c) = I • s • L c)
    (ha : a x = s • a' x)
    (hb : (fun y => e y ⋏ᵢ f y) =ᶠ[𝓝 x] (fun y => Alternating.map L.toContinuousLinearMap (e' y ⋏ᵢ f' y)))
    (l : Alternating E ℝ 1) :
    weightedTorsion e f a l x = Alternating.map L.toContinuousLinearMap (weightedTorsion e' f' a' l x) := by
  have hi (n : Alternating E ℂ 3) : Alternating.map L.toContinuousLinearMap (I • n) =
      I • s • Alternating.map L.toContinuousLinearMap n :=
    ContinuousAlternatingMap.ext fun v => hL (n v)
  have hb' : e x ⋏ᵢ f x = Alternating.map L.toContinuousLinearMap (e' x ⋏ᵢ f' x) := hb.self_of_nhds
  simp only [weightedTorsion]
  rw [dr_congr_aux hb, dr_map_cle L (fun y => e' y ⋏ᵢ f' y) x,
    hb', ha, Alternating.scalarWedge_smul_left, Alternating.map_add_right, Alternating.map_add_right, hi, Alternating.map_scalarWedge, Alternating.map_scalarWedge]

lemma weightedTorsion_phase (ha : a x = a' x) {z : ℂ} (hz : z ≠ 0)
    (hb : ∀ᶠ y in 𝓝 x, e y ⋏ᵢ f y = z • (e' y ⋏ᵢ f' y)) (l : Alternating E ℝ 1) :
    weightedTorsion e f a l x = z • weightedTorsion e' f' a' l x := by
  let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 z hz)
  exact weightedTorsion_transport L 1 (fun c => by rw [one_smul]; exact smul_comm z I c)
    (ha.trans (one_smul ℝ _).symm) hb l

lemma FrameIdentities.eq_of_phase (h : FrameIdentities w e f a x) (h' : FrameIdentities w' e' f' a' x)
    (hg : (w x).metric = (w' x).metric) (hs : (w x).area = (w' x).area)
    (ha : a x = a' x)
    (hq : ∀ᶠ y in 𝓝 x, (w y).weight = (w' y).weight)
    {z : ℂ} (hz : ‖z‖ = 1)
    (hb : ∀ᶠ y in 𝓝 x, e y ⋏ᵢ f y = z • (e' y ⋏ᵢ f' y)) :
    w x = w' x := by
  rw [h.g, h'.g] at hg
  rw [h.area, h'.area] at hs
  rw [h.frame, h'.frame, hq.self_of_nhds, h.l_eq h' hq]
  exact ofFrame_eq hg hs hz hb.self_of_nhds
    (weightedTorsion_phase ha (norm_ne_zero_iff.mp (hz ▸ one_ne_zero)) hb _)

lemma weightedTorsion_swap (e f : Form X ℂ 1) (a : Form X ℝ 1) (l : Alternating E ℝ 1) (x : X) :
    weightedTorsion f e a l x = -weightedTorsion e f a l x := by
  rw [← neg_one_smul ℂ]
  apply weightedTorsion_phase rfl (neg_ne_zero.mpr one_ne_zero)
  exact .of_forall fun y => by rw [neg_one_smul, SignedCalibration.swap_complexWedge]

lemma FrameIdentities.swap (h : FrameIdentities w e f a x) : FrameIdentities w f e a x := by
  refine ⟨h.weight_pos, h.logDerivative, h.curvature, ?_⟩
  rw [weightedTorsion_swap, ofFrame_swap]
  exact h.frame

lemma weightedTorsion_conj (e f : Form X ℂ 1) (a : Form X ℝ 1) (l : Alternating E ℝ 1) (x : X) :
    weightedTorsion (fun y => conjPart (e y)) (fun y => conjPart (f y)) (fun y => -a y) l x =
      conjPart (weightedTorsion e f a l x) := by
  refine weightedTorsion_transport Complex.conjCLE (-1) (fun c => by simp) (neg_one_smul ℝ _).symm
    (.of_forall fun y => ?_) _
  exact (conjPart_complexWedge (e y) (f y)).symm

lemma FrameIdentities.flip (h : FrameIdentities w e f a x) :
    FrameIdentities (fun y => (w y).flip) (fun y => conjPart (e y)) (fun y => conjPart (f y))
      (fun y => -a y) x := by
  refine ⟨h.weight_pos, h.logDerivative, ?_, ?_⟩
  · change exteriorDerivative (fun y => -a y) x = -(w x).area
    rw [← h.curvature]
    exact dr_map_cle (ContinuousLinearEquiv.neg ℝ) _ _
  · simp only [weightedTorsion_conj, q_flip, l_flip]
    rw [← flip_ofFrame]
    exact congrArg SignedCalibration.flip h.frame

end

variable {w w' : P → X → SignedCalibration E} {e f e' f' : P → Form X ℂ 1} {a a' : P → Form X ℝ 1}

/-! ## Local smooth presentations -/

lemma LocalFrame.law (h : LocalFrame w e f a p x) : FrameIdentities (w p) (e p) (f p) (a p) x :=
  h.laws.self_of_nhds

lemma LocalFrame.regular (h : LocalFrame w e f a p x) : RegularAt w p x := ⟨_, _, _, h⟩

lemma RegularAt.rep (h : RegularAt w p x) : (w p x).Representable := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.law.rep

lemma RegularAt.pos (h : RegularAt w p x) : 0 < (w p x).weight := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.law.weight_pos

lemma RegularAt.q (h : RegularAt w p x) : SmoothAt ⊤ (fun z : P × X => (w z.1 z.2).weight)
    (p, x) := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.smoothWeight

lemma RegularAt.l_eq (h : RegularAt w p x) :
    (w p x).logDerivative = Alternating.of1 (diff (fun y => Real.log (w p y).weight) x) := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.law.logDerivative

private lemma log_smoothAt {x : ℝ} (hx : 0 < x) : SmoothAt ⊤ Real.log x :=
  .of_contDiffOn Real.contDiffOn_log (isOpen_compl_singleton.mem_nhds hx.ne')

lemma RegularAt.logq (h : RegularAt w p x) :
    SmoothAt ⊤ (fun z : P × X => Real.log (w z.1 z.2).weight) (p, x) :=
  (log_smoothAt h.pos).comp_of_eq h.q rfl

lemma RegularAt.l_eq' [Manifolds.RegularModel X ⊤] (h : RegularAt w p x) :
    (w p x).logDerivative = (w p x).weight⁻¹ • Alternating.of1 (diff (fun y => (w p y).weight) x) := by
  have hq : SmoothAt ⊤ (fun y => (w p y).weight) x :=
    h.q.comp (f := Prod.mk p) (smoothAt_const.prodMk smoothAt_id)
  rw [h.l_eq, show (fun y => Real.log (w p y).weight) = Real.log ∘ (fun y => (w p y).weight) from rfl,
      diff_comp (f := fun y => (w p y).weight) (x := x) ((log_smoothAt h.pos).of_le le_top) (hq.of_le le_top),
      diff_selfModel, (Real.hasDerivAt_log h.pos.ne').hasFDerivAt.fderiv]
  ext v
  exact mul_comm _ _

lemma RegularAt.g (h : RegularAt w p x) :
    (((tangentBundle X).hom (tangentBundle X).dual).pull Prod.snd).SmoothSectionAt ⊤
      (fun z : P × X => (w z.1 z.2).metric) (p, x) := by
  obtain ⟨_, _, _, h⟩ := h
  exact (h.smoothFirst.complexGram.add h.smoothSecond.complexGram).congr_of_eventuallyEq (h.laws.mono fun _ hl => hl.g)

lemma RegularAt.area (h : RegularAt w p x) : SmoothFormFamilyAt (fun p x => (w p x).area) p x := by
  obtain ⟨_, _, _, h⟩ := h
  exact (h.smoothFirst.complexArea.add h.smoothSecond.complexArea).congr (h.laws.mono fun _ hl => hl.area)

lemma RegularAt.volume (h : RegularAt w p x) : SmoothFormFamilyAt (fun p x => (w p x).volume) p x :=
  (h.area.swedge h.area).const_smul _

lemma LocalFrame.reparam {r : Q → P} {q : Q} (h : LocalFrame w e f a (r q) x) (hr : SmoothAt ⊤ r q) :
    LocalFrame (fun t => w (r t)) (fun t => e (r t)) (fun t => f (r t)) (fun t => a (r t)) q x := by
  have ht : SmoothAt ⊤ (fun z : Q × X => (r z.1, z.2)) (q, x) :=
    (hr.comp smoothAt_fst).prodMk smoothAt_snd
  refine ⟨h.smoothWeight.comp_of_eq ht rfl, h.smoothFirst.reparam hr, h.smoothSecond.reparam hr, h.smoothConnection.reparam hr, ?_⟩
  exact ht.continuousAt.eventually h.laws

lemma RegularAt.reparam {r : Q → P} {q : Q} (h : RegularAt w (r q) x) (hr : SmoothAt ⊤ r q) :
    RegularAt (fun t => w (r t)) q x := by
  obtain ⟨_, _, _, h⟩ := h
  exact (h.reparam hr).regular

lemma RegularAt.forgetSign (h : RegularAt w p x) : CalibrationClass.RegularAt
    (fun p x => (w p x).forgetSign) p x :=
  ⟨w, h, Eventually.of_forall fun _ => rfl⟩

variable [Manifolds.RegularModel X ⊤]

lemma LocalFrame.congr (h : LocalFrame w e f a p x)
    (hw : ∀ᶠ z in 𝓝 (p, x), w' z.1 z.2 = w z.1 z.2)
    (he : ∀ᶠ z in 𝓝 (p, x), e' z.1 z.2 = e z.1 z.2)
    (hf : ∀ᶠ z in 𝓝 (p, x), f' z.1 z.2 = f z.1 z.2)
    (ha : ∀ᶠ z in 𝓝 (p, x), a' z.1 z.2 = a z.1 z.2) :
    LocalFrame w' e' f' a' p x := by
  refine ⟨?_, h.smoothFirst.congr he, h.smoothSecond.congr hf, h.smoothConnection.congr ha, ?_⟩
  · exact h.smoothWeight.congr_of_eventuallyEq (hw.mono fun _ => congrArg SignedCalibration.weight)
  · filter_upwards [h.laws, hw.eventually_nhds, he.eventually_nhds,
      hf.eventually_nhds, ha.eventually_nhds] with z hl hw he hf ha
    have ht : Tendsto (Prod.mk z.1) (𝓝 z.2) (𝓝 z) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact hl.congr (ht.eventually hw) (ht.eventually he) (ht.eventually hf) (ht.eventually ha)

lemma LocalFrame.congr_w (h : LocalFrame w e f a p x)
    (hw : ∀ᶠ z in 𝓝 (p, x), w' z.1 z.2 = w z.1 z.2) :
    LocalFrame w' e f a p x :=
  h.congr hw (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)

lemma RegularAt.congr (h : RegularAt w p x)
    (hw : ∀ᶠ z in 𝓝 (p, x), w' z.1 z.2 = w z.1 z.2) : RegularAt w' p x := by
  obtain ⟨_, _, _, h⟩ := h
  exact (h.congr_w hw).regular

/-! ## Changing presentations -/

lemma LocalFrame.swap (h : LocalFrame w e f a p x) : LocalFrame w f e a p x :=
  ⟨h.smoothWeight, h.smoothSecond, h.smoothFirst, h.smoothConnection, h.laws.mono fun _ hl => hl.swap⟩

lemma LocalFrame.flip (h : LocalFrame w e f a p x) :
    LocalFrame (fun p x => (w p x).flip)
      (fun p x => conjPart (e p x)) (fun p x => conjPart (f p x)) (fun p x => -a p x) p x :=
  ⟨h.smoothWeight, h.smoothFirst.conjPart, h.smoothSecond.conjPart, h.smoothConnection.neg, h.laws.mono fun _ hl => hl.flip⟩

lemma LocalFrame.eq_of_phase (h : LocalFrame w e f a p x) (h' : LocalFrame w' e' f' a' p x)
    (hg : (w p x).metric = (w' p x).metric) (hs : (w p x).area = (w' p x).area)
    (ha : a p x = a' p x)
    (hq : ∀ᶠ y in 𝓝 x, (w p y).weight = (w' p y).weight)
    {z : ℂ} (hz : ‖z‖ = 1)
    (hb : ∀ᶠ y in 𝓝 x, e p y ⋏ᵢ f p y = z • (e' p y ⋏ᵢ f' p y)) :
    w p x = w' p x :=
  h.law.eq_of_phase h'.law hg hs ha hq hz hb

lemma RegularAt.flip (h : RegularAt w p x) : RegularAt (fun p x => (w p x).flip) p x := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.flip.regular

lemma RegularAt.signed (h : RegularAt w p x) (s : ℤ) :
    RegularAt (fun p x => signed s (w p x)) p x := by
  rcases le_or_gt 0 s with hs | hs
  · simpa only [signed_of_nonneg _ hs] using h
  · simpa only [signed_of_neg _ hs] using h.flip

end SignedCalibration

/-! ## CalibrationClass regularity -/

namespace CalibrationClass
variable {w w' : P → X → CalibrationClass E}

lemma RegularAt.congr (h : RegularAt w p x)
    (hw : ∀ᶠ z in 𝓝 (p, x), w' z.1 z.2 = w z.1 z.2) : RegularAt w' p x := by
  obtain ⟨_, hr, he⟩ := h
  exact ⟨_, hr, (he.and hw).mono fun _ h => h.1.trans h.2.symm⟩

lemma RegularAt.rep (h : RegularAt w p x) : (w p x).Representable := by
  obtain ⟨v, hr, he⟩ := h
  have : (v p x).forgetSign = w p x := he.self_of_nhds
  exact this ▸ hr.rep.forgetSign

lemma RegularAt.pos (h : RegularAt w p x) : 0 < (w p x).weight := by
  obtain ⟨v, hr, he⟩ := h
  have : (v p x).forgetSign = w p x := he.self_of_nhds
  rw [← this]; exact hr.pos

lemma RegularAt.q (h : RegularAt w p x) : SmoothAt ⊤ (fun z : P × X => (w z.1 z.2).weight)
    (p, x) := by
  obtain ⟨_, hr, he⟩ := h
  exact hr.q.congr_of_eventuallyEq (he.mono fun _ h => congrArg CalibrationClass.weight h.symm)

lemma RegularAt.g (h : RegularAt w p x) :
    (((tangentBundle X).hom (tangentBundle X).dual).pull Prod.snd).SmoothSectionAt ⊤
      (fun z : P × X => (w z.1 z.2).metric) (p, x) := by
  obtain ⟨_, hr, he⟩ := h
  exact hr.g.congr_of_eventuallyEq (he.mono fun _ h => congrArg CalibrationClass.metric h.symm)

lemma RegularAt.volume (h : RegularAt w p x) : SmoothFormFamilyAt
    (fun p x => (w p x).volume) p x := by
  obtain ⟨v, hr, he⟩ := h
  exact hr.volume.congr (he.mono fun _ h => by rw [← h, SignedCalibration.volume_forgetSign])

lemma RegularAt.reparam {r : Q → P} {q : Q} (h : RegularAt w (r q) x) (hr : SmoothAt ⊤ r q) :
    RegularAt (fun t => w (r t)) q x := by
  have ht : SmoothAt ⊤ (fun z : Q × X => (r z.1, z.2)) (q, x) :=
    (hr.comp smoothAt_fst).prodMk smoothAt_snd
  obtain ⟨_, hv, he⟩ := h
  exact ⟨_, hv.reparam hr, ht.continuousAt.eventually he⟩

lemma RegularAt.l_eq [Manifolds.RegularModel X ⊤] (h : RegularAt w p x) :
    (w p x).logDerivative = Alternating.of1 (diff (fun y => Real.log (w p y).weight) x) := by
  obtain ⟨v, hv, he⟩ := h
  have ht : Tendsto (Prod.mk p) (𝓝 x) (𝓝 (p, x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hq : (fun y => Real.log (w p y).weight) =ᶠ[𝓝 x] (fun y => Real.log (v p y).weight) :=
    (ht.eventually he).mono fun _ h => congrArg (Real.log ∘ CalibrationClass.weight) h.symm
  rw [diff_congr hq, ← hv.l_eq]
  exact congrArg CalibrationClass.logDerivative (show (v p x).forgetSign = w p x from he.self_of_nhds).symm

end CalibrationClass

/-! ## Persistence on a neighborhood -/

variable [Manifolds.RegularModel X ⊤]

lemma SmoothFormFamilyAt.eventually {n : ℕ} {a : P → Form X F n} (h : SmoothFormFamilyAt a p x) :
    ∀ᶠ z in 𝓝 (p, x), SmoothFormFamilyAt a z.1 z.2 := by
  have hb : ((1 : VectorBundle X F).forms n).Regular ⊤ :=
    (regular_tangentBundle_of_le X le_top).alternatingTensors Bundle.regular_one n
  unfold SmoothFormFamilyAt at h ⊢
  exact h.eventually (hb.pull smooth_snd _)

namespace SignedCalibration
variable {w w' : P → X → SignedCalibration E} {e f e' f' : P → Form X ℂ 1} {a a' : P → Form X ℝ 1}

lemma LocalFrame.eventually (h : LocalFrame w e f a p x) :
    ∀ᶠ z in 𝓝 (p, x), LocalFrame w e f a z.1 z.2 := by
  filter_upwards [h.smoothWeight.eventually, h.smoothFirst.eventually, h.smoothSecond.eventually,
    h.smoothConnection.eventually, h.laws.eventually_nhds] with z hq he hf ha hl
  exact ⟨hq, he, hf, ha, hl⟩

lemma RegularAt.eventually (h : RegularAt w p x) :
    ∀ᶠ z in 𝓝 (p, x), RegularAt w z.1 z.2 := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.eventually.mono fun _ hy => hy.regular

end SignedCalibration

lemma CalibrationClass.RegularAt.eventually {w : P → X → CalibrationClass E} (h : RegularAt w p x) :
    ∀ᶠ z in 𝓝 (p, x), RegularAt w z.1 z.2 := by
  obtain ⟨v, hv, he⟩ := h
  exact (hv.eventually.and he.eventually_nhds).mono fun _ h => ⟨v, h⟩

end Yamabe.Surgery

end

end OAI
