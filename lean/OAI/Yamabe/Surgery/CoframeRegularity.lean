module

public import OAI.Yamabe.Surgery.CoframeLocal
public import OAI.Yamabe.Surgery.CoframePairIdentities
public import OAI.Yamabe.Surgery.CalibrationPullback
public import OAI.Yamabe.Surgery.CoframeExteriorDerivative
import OAI.Yamabe.Surgery.CoframeWedgeCalculus
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Manifolds.ProductModel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace OAI

/-!
# Regularity of surface calibration recipes: operations

Pullback preserves the local differential laws. Most importantly, regular
families can be paired: the torsion law for a pair of Lines models exactly
the torsion law in a signed calibration by the product rule. Therefore families of
Lines can be used as building blocks for AK recipes.
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery.SurfaceCalibration

open Manifolds Filter Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P X Y : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  [Manifolds.RegularModel X ⊤] [Manifolds.RegularModel Y ⊤]
  {p : P} {x : X}

/-! ## Smooth germs -/

section
variable {w : P → X → SurfaceCalibration E} {e : P → Form X ℂ 1} {a : P → Form X ℝ 1}

lemma LocalFrame.eventually (h : LocalFrame w e a p x) :
    ∀ᶠ z in 𝓝 (p,x), LocalFrame w e a z.1 z.2 := by
  filter_upwards [h.smoothWeight.eventually, h.smoothFirst.eventually, h.smoothConnection.eventually, h.laws.eventually_nhds]
    with z hq he ha hl
  exact ⟨hq,he,ha,hl⟩

lemma RegularAt.eventually (h : RegularAt w p x) :
    ∀ᶠ z in 𝓝 (p,x), RegularAt w z.1 z.2 := by
  obtain ⟨_,_,h⟩ := h
  exact h.eventually.mono fun _ h => h.regular

omit [Manifolds.RegularModel X ⊤] in
private lemma log_smoothAt {x : ℝ} (hx : 0 < x) : SmoothAt ⊤ Real.log x :=
  .of_contDiffOn Real.contDiffOn_log (isOpen_compl_singleton.mem_nhds hx.ne')

omit [Manifolds.RegularModel X ⊤] in
lemma RegularAt.logq (h : RegularAt w p x) :
    SmoothAt ⊤ (fun z : P × X => Real.log (w z.1 z.2).weight) (p, x) :=
  (log_smoothAt h.pos).comp_of_eq h.q rfl

lemma RegularAt.l_eq' (h : RegularAt w p x) :
    (w p x).logDerivative = (w p x).weight⁻¹ • Alternating.of1 (diff (fun y => (w p y).weight) x) := by
  have hq : SmoothAt ⊤ (fun y => (w p y).weight) x :=
    h.q.comp (f := Prod.mk p) (smoothAt_const.prodMk smoothAt_id)
  rw [h.l_eq, show (fun y => Real.log (w p y).weight) = Real.log ∘ (fun y => (w p y).weight) from rfl,
      diff_comp (f := fun y => (w p y).weight) (x := x) ((log_smoothAt h.pos).of_le le_top) (hq.of_le le_top),
      diff_selfModel, (Real.hasDerivAt_log h.pos.ne').hasFDerivAt.fderiv]
  ext v
  exact mul_comm _ _

omit [Manifolds.RegularModel X ⊤] in
lemma RegularAt.slice_logq (h : RegularAt w p x) :
    SmoothAt ⊤ (fun y => Real.log (w p y).weight) x :=
  h.logq.comp (f := Prod.mk p) (smoothAt_const.prodMk smoothAt_id)

lemma RegularAt.l (h : RegularAt w p x) : SmoothFormFamilyAt (fun p x => (w p x).logDerivative) p x :=
  (SmoothFormFamilyAt.diff (f := fun p x => Real.log (w p x).weight) h.logq).congr
    (h.eventually.mono fun _ h => h.l_eq)

/-! ## Sign -/

lemma LocalFrame.flip (h : LocalFrame w e a p x) :
    LocalFrame (fun p x => (w p x).flip)
      (fun p x => conjPart (e p x)) (fun p x => -a p x) p x := by
  refine ⟨h.smoothWeight,h.smoothFirst.conjPart,h.smoothConnection.neg,?_⟩
  filter_upwards [h.eventually] with z h
  refine ⟨h.law.weight_pos,h.law.logDerivative,?_,?_⟩
  · rw [exteriorDerivative_neg, area_flip, h.law.curvature]
  · simp only [q_flip, l_flip]
    conv_lhs => rw [h.law.frame, flip_ofFrame]
    congr 1
    rw [weightedTorsion, weightedTorsion, exteriorDerivative_conjPart (h.smoothFirst.slice.of_le le_top)]
    blade

lemma RegularAt.flip (h : RegularAt w p x) : RegularAt (fun p x => (w p x).flip) p x := by
  obtain ⟨_,_,h⟩ := h
  exact h.flip.regular

lemma RegularAt.signed (h : RegularAt w p x) (s : ℤ) :
    RegularAt (fun p x => signed s (w p x)) p x := by
  rcases le_or_gt 0 s with hs | hs
  · simpa only [signed_of_nonneg _ hs] using h
  · simpa only [signed_of_neg _ hs] using h.flip

end

/-! ## Pullback -/

section
variable {w : P → Y → SurfaceCalibration F} {e : P → Form Y ℂ 1} {a : P → Form Y ℝ 1}

lemma LocalFrame.pull {f : P → X → Y}
    (h : LocalFrame w e a p (f p x))
    (hf : SmoothAt ⊤ (fun z : P × X => f z.1 z.2) (p,x)) :
    LocalFrame (fun p x => SurfaceCalibration.pull (diff (f p) x) (w p (f p x)))
      (fun p => Manifolds.pullForm (f p) (e p))
      (fun p => Manifolds.pullForm (f p) (a p)) p x := by
  have hg : SmoothAt ⊤ (fun z : P × X => (z.1,f z.1 z.2)) (p,x) :=
    smoothAt_fst.prodMk hf
  refine ⟨h.smoothWeight.comp_of_eq hg rfl, h.smoothFirst.pull hf, h.smoothConnection.pull hf, ?_⟩
  filter_upwards [hg.continuousAt.eventually h.eventually, hf.eventually]
    with ⟨p,x⟩ h hf
  dsimp only at h hf ⊢
  have hs : SmoothAt ⊤ (f p) x := hf.comp (smoothAt_const.prodMk smoothAt_id)
  refine ⟨h.law.weight_pos, ?_, ?_, ?_⟩
  · simp only [l_pull, q_pull]
    rw [h.law.logDerivative]
    exact (congrArg Alternating.of1
      (diff_comp (h.regular.slice_logq.of_le le_top) (hs.of_le le_top))).symm
  · rw [exteriorDerivative_pullForm (h.smoothConnection.slice.of_le le_top) (hs.of_le le_top), area_pull]
    exact congrArg _ h.law.curvature
  · simp only [q_pull, l_pull]
    conv_lhs => rw [h.law.frame, pull_ofFrame]
    rw [weightedTorsion, weightedTorsion, exteriorDerivative_pullForm (h.smoothFirst.slice.of_le le_top) (hs.of_le le_top),
      Alternating.pull_add, Alternating.pull_add, pull_smul_complex, Alternating.pull_scalarWedge, Alternating.pull_scalarWedge]
    rfl

lemma LocalFrame.pullFamily {f : X → Y}
    (h : LocalFrame w e a p (f x)) (hf : SmoothAt ⊤ f x) :
    LocalFrame (SurfaceCalibration.pullFamily f w)
      (fun p => Manifolds.pullForm f (e p))
      (fun p => Manifolds.pullForm f (a p)) p x :=
  LocalFrame.pull (f := fun _ => f) h (hf.comp smoothAt_snd)

lemma RegularAt.pull {f : P → X → Y} (h : RegularAt w p (f p x))
    (hf : SmoothAt ⊤ (fun z : P × X => f z.1 z.2) (p,x)) :
    RegularAt (fun p x => SurfaceCalibration.pull (diff (f p) x) (w p (f p x))) p x := by
  obtain ⟨_,_,h⟩ := h
  exact (LocalFrame.pull (f := f) h hf).regular

lemma RegularAt.pullFamily {f : X → Y} (h : RegularAt w p (f x)) (hf : SmoothAt ⊤ f x) :
    RegularAt (SurfaceCalibration.pullFamily f w) p x := by
  obtain ⟨_,_,h⟩ := h
  exact (h.pullFamily hf).regular

end

/-! ## Pairing -/

lemma weightedTorsion_pair
    {e f : Form X ℂ 1}
    (he : ((1 : VectorBundle X ℂ).forms 1).SmoothSectionAt 1 e x)
    (hf : ((1 : VectorBundle X ℂ).forms 1).SmoothSectionAt 1 f x)
    (a b : Form X ℝ 1) (l k : Alternating E ℝ 1) :
    fuse (e x) (f x) (weightedTorsion e a l x) (weightedTorsion f b k x) =
      SignedCalibration.weightedTorsion e f (fun y => a y + b y) (l+k) x := by
  simp only [fuse,weightedTorsion,SignedCalibration.weightedTorsion]
  rw [exteriorDerivative_complexWedge he hf]
  blade

section
variable {w v : P → X → SurfaceCalibration E} {e f : P → Form X ℂ 1} {a b : P → Form X ℝ 1}

private lemma diff_add_real {f g : X → ℝ} (hf : SmoothAt 1 f x) (hg : SmoothAt 1 g x) :
    diff (fun y => f y + g y) x = diff f x + diff g x :=
  diffWithin_eq (uniqueDiffOnLeaves_univ.uniqueDiffWithinLeaf (Set.mem_univ _)) ((SmoothWithin.hasFDerivWithinAt_inChart hf).add
    (SmoothWithin.hasFDerivWithinAt_inChart hg))

private lemma log_rule (hw : RegularAt w p x) (hv : RegularAt v p x) :
    (w p x).logDerivative + (v p x).logDerivative =
      Alternating.of1 (diff (fun y => Real.log ((w p y).weight * (v p y).weight)) x) := by
  have h : (fun y => Real.log ((w p y).weight * (v p y).weight)) =ᶠ[𝓝 x]
      (fun y => Real.log (w p y).weight + Real.log (v p y).weight) := by
    have hg : Tendsto (fun y => (p,y)) (𝓝 x) (𝓝 (p,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hg.eventually hw.eventually, hg.eventually hv.eventually] with y hw hv
    exact Real.log_mul hw.pos.ne' hv.pos.ne'
  rw [hw.l_eq, hv.l_eq, diff_congr h,
    diff_add_real (hw.slice_logq.of_le le_top) (hv.slice_logq.of_le le_top)]
  rfl

lemma LocalFrame.pair (hw : LocalFrame w e a p x) (hv : LocalFrame v f b p x) :
    SignedCalibration.LocalFrame (fun p x => SurfaceCalibration.pair (w p x) (v p x)) e f
      (fun p x => a p x + b p x) p x := by
  refine ⟨hw.smoothWeight.mul hv.smoothWeight, hw.smoothFirst, hv.smoothFirst, hw.smoothConnection.add hv.smoothConnection, ?_⟩
  filter_upwards [hw.eventually,hv.eventually] with ⟨p,x⟩ hw hv
  dsimp only at hw hv ⊢
  refine ⟨mul_pos hw.law.weight_pos hv.law.weight_pos, log_rule hw.regular hv.regular, ?_, ?_⟩
  · rw [exteriorDerivative_add (hw.smoothConnection.slice.of_le le_top) (hv.smoothConnection.slice.of_le le_top),
      hw.law.curvature, hv.law.curvature, area_pair]
  · simp only [l_pair,q_pair]
    conv_lhs => rw [hw.law.frame, hv.law.frame, pair_ofFrame]
    rw [weightedTorsion_pair (hw.smoothFirst.slice.of_le le_top) (hv.smoothFirst.slice.of_le le_top)]

lemma RegularAt.pair (hw : RegularAt w p x) (hv : RegularAt v p x) :
    SignedCalibration.RegularAt (fun p x => SurfaceCalibration.pair (w p x) (v p x)) p x := by
  obtain ⟨_,_,hw⟩ := hw
  obtain ⟨_,_,hv⟩ := hv
  exact ⟨_,_,_,hw.pair hv⟩

end

section
variable {w : P → X → SurfaceCalibration E} {v : P → Y → SurfaceCalibration F}
  {e : P → Form X ℂ 1} {f : P → Form Y ℂ 1}
  {a : P → Form X ℝ 1} {b : P → Form Y ℝ 1} {x : X × Y}

lemma LocalFrame.fst (hw : LocalFrame w e a p x.1) :
    LocalFrame (fun p x => SurfaceCalibration.pull (.fst ℝ E F) (w p x.1))
      (fun p x => Alternating.pull (.fst ℝ E F) (e p x.1))
      (fun p x => Alternating.pull (.fst ℝ E F) (a p x.1)) p x := by
  have h := LocalFrame.pull (f := fun _ => Prod.fst) (x := x) hw (smoothAt_snd.fst)
  change LocalFrame _
    (fun p x => Alternating.pull (diff Prod.fst x) (e p x.1))
    (fun p x => Alternating.pull (diff Prod.fst x) (a p x.1)) p x at h
  simpa only [diff_prod1] using h

lemma RegularAt.fst (hw : RegularAt w p x.1) :
    RegularAt (fun p x => SurfaceCalibration.pull (.fst ℝ E F) (w p x.1)) p x := by
  obtain ⟨_,_,hw⟩ := hw
  exact (LocalFrame.fst hw).regular

lemma LocalFrame.snd (hw : LocalFrame v f b p x.2) :
    LocalFrame (fun p x => SurfaceCalibration.pull (.snd ℝ E F) (v p x.2))
      (fun p x => Alternating.pull (.snd ℝ E F) (f p x.2))
      (fun p x => Alternating.pull (.snd ℝ E F) (b p x.2)) p x := by
  have h := LocalFrame.pull (f := fun _ => Prod.snd) (x := x) hw (smoothAt_snd.snd)
  change LocalFrame _
    (fun p x => Alternating.pull (diff Prod.snd x) (f p x.2))
    (fun p x => Alternating.pull (diff Prod.snd x) (b p x.2)) p x at h
  simpa only [diff_prod2] using h

lemma RegularAt.snd (hw : RegularAt v p x.2) :
    RegularAt (fun p x => SurfaceCalibration.pull (.snd ℝ E F) (v p x.2)) p x := by
  obtain ⟨_,_,hw⟩ := hw
  exact (LocalFrame.snd hw).regular

lemma LocalFrame.prod (hw : LocalFrame w e a p x.1) (hv : LocalFrame v f b p x.2) :
    SignedCalibration.LocalFrame (fun p x => SurfaceCalibration.prod (w p x.1) (v p x.2))
      (fun p x => Alternating.pull (.fst ℝ E F) (e p x.1))
      (fun p x => Alternating.pull (.snd ℝ E F) (f p x.2))
      (fun p x => Alternating.pull (.fst ℝ E F) (a p x.1) + Alternating.pull (.snd ℝ E F) (b p x.2))
      p x :=
  (LocalFrame.fst (x := x) hw).pair (LocalFrame.snd hv)

lemma RegularAt.prod (hw : RegularAt w p x.1) (hv : RegularAt v p x.2) :
    SignedCalibration.RegularAt (fun p x => SurfaceCalibration.prod (w p x.1) (v p x.2)) p x := by
  obtain ⟨_,_,hw⟩ := hw
  obtain ⟨_,_,hv⟩ := hv
  exact ⟨_,_,_,LocalFrame.prod hw hv⟩

end

end Yamabe.Surgery.SurfaceCalibration

end

end OAI
