module

public import OAI.Yamabe.Monopole.KineticEnergyDef
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Manifolds.Bundle.ConfigFamilies
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.EquationPullbackDef
import OAI.Yamabe.Monopole.EquationRegular
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Monopole.OperatorNaturality

namespace OAI

/-! Kinetic energy inequalities, regularity, and naturality. -/

set_option autoImplicit false

namespace Yamabe.Monopole.Equation

open Manifolds
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E] [FiniteDimensional ℝ E]
  {q : Equation X} {B C : Bundle X SpinGaugeGroup} {z : Configuration X} {s : Set X} {x : X}

omit [FiniteDimensional ℝ E] in
theorem kineticFrame (h : (q.solderForm x).IsInvertible) :
    IsGramFrame (q.metric x) (q.solderForm.frame x) :=
  (IsGramIso.of_pull (Gram.std E4) h).frame (Rn.basis 4)

public theorem kinW_eq_hom (h : (q.solderForm x).IsInvertible) :
    q.kinW B z s x =
      (q.metric x).hom (Gram.std Spinor)
        (q.nablaW B z.A z.v s x) (q.nablaW B z.A z.v s x) :=
  by rw [(kineticFrame h).hom]
     simp only [Gram.std_apply, real_inner_self_eq_norm_sq, kinW]

public theorem kineticDensity_eq_hom (h : (q.solderForm x).IsInvertible) :
    q.kineticDensity B z x =
      (q.metric x).hom (Gram.std Spinor)
        (q.nabla B z.A z.v x) (q.nabla B z.A z.v x) :=
  kinW_eq_hom h

public theorem kinW_eq_zero (h : (q.solderForm x).IsInvertible) :
    q.kinW B z s x = 0 ↔ q.nablaW B z.A z.v s x = 0 :=
  by rw [kinW_eq_hom h]
     exact ((kineticFrame h).isGram.hom (.std Spinor)).self_eq_zero

public theorem kineticDensity_eq_zero (h : (q.solderForm x).IsInvertible) :
    q.kineticDensity B z x = 0 ↔ q.nabla B z.A z.v x = 0 :=
  kinW_eq_zero h

public theorem sq_norm_nablaW_le (h : (q.solderForm x).IsInvertible) (e : E) :
    ‖q.nablaW B z.A z.v s x e‖ ^ 2 ≤ q.kinW B z s x * q.metric x e e :=
  by rw [kinW_eq_hom h]
     exact (kineticFrame h).isGram.norm_sq_apply_le _ _

public theorem sq_norm_nabla_le (h : (q.solderForm x).IsInvertible) (e : E) :
    ‖q.nabla B z.A z.v x e‖ ^ 2 ≤ q.kineticDensity B z x * q.metric x e e :=
  sq_norm_nablaW_le h e

open Filter Set

/-- Continuity along arbitrary index set via Gram regularity. -/
theorem cont {Z : Type} [TopologicalSpace Z] [Space Z]
    {r : Z → Equation X} {w : Z → Configuration X} {a : Z → X} {t : Set Z}
    (hi : ∀ z ∈ t, ((r z).solderForm (a z)).IsInvertible)
    (hr : (((tangentBundle X).hom (B.rotationBundle.push (OrthogonalAction.rot SO4 E4))).pull a).SmoothSectionOn ⊤
      (fun z => (r z).solderForm (a z)) t)
    (hw : (((tangentBundle X).hom B.positiveSpinors).pull a).SmoothSectionOn 0
      (fun z => (r z).nablaW B (w z).A (w z).v s (a z)) t) :
    ContinuousOn (fun z => (r z).kinW B (w z) s (a z)) t := by
  let T := (tangentBundle X).pull a
  let P := (B.rotationBundle.push (OrthogonalAction.rot SO4 E4)).pull a
  let Q := B.positiveSpinors.pull a
  let n z := (r z).nablaW B (w z).A (w z).v s (a z)
  suffices ContinuousOn (fun z => ((r z).metric (a z)).hom (Gram.std Spinor) (n z) (n z)) t from
    this.congr fun z hz => kinW_eq_hom (hi z hz)
  intro z hz
  have hp : P.SmoothFiberMetricWithin 0 (fun _ => Gram.std E4) t z :=
    Bundle.smoothFiberMetricWithin_of_invariant (.std _) (Eventually.of_forall fun y =>
      OrthogonalAction.iso (B.rotationBundle.frame (a z) (a y)))
  have hq : Q.SmoothFiberMetricWithin 0 (fun _ => Gram.std Spinor) t z :=
    Bundle.smoothFiberMetricWithin_of_invariant (.std _) (Eventually.of_forall fun y =>
      SpinGaugeGroup.inner_pos (B.frame (a z) (a y)))
  have ht : T.SmoothFiberMetricWithin 0 (fun y => (r y).metric (a y)) t z :=
    hp.pull ((hr z hz).of_le le_top) (hi z hz).injective
  have hn : (T.hom Q).SmoothSectionWithin 0 n t z := hw z hz
  apply SmoothWithin.continuousWithinAt (n := 0)
  exact (((ht.hom hq).smoothSectionWithin.clm_apply hn).clm_apply hn)

omit [FiniteDimensional ℝ E] in
theorem inv_Q (hq : q.RegularBackgroundOn B.rotationBundle s) (hx : x ∈ s) :
    (q.solderForm x).IsInvertible :=
  (hq.solder x hx).2.self_of_nhdsWithin (mem_insert ..)

variable [RegularModel X ⊤]

public theorem continuousOn_kinW (hs : UniqueDiffOnLeaves s) (hB : B.RegularOn ⊤ s)
    (hq : q.RegularBackgroundOn B.rotationBundle s) (hz : B.SmoothConfigOn 1 z s) :
    ContinuousOn (q.kinW B z s) s := by
  refine cont (a := id) (r := fun _ => q) (w := fun _ => z)
    (fun x hx => inv_Q hq hx) (fun x hx => (hq.solder x hx).1)
    (fun x hx => Equation.vw_nablaW hx hs (hB x hx) ((hq.alpha x hx).of_le le_top)
      ((hz x hx).1.of_le bot_le) (by simpa only [zero_add] using (hz x hx).2))

public theorem continuous_kineticDensity (hB : B.Regular ⊤)
    (hq : q.RegularBackground B.rotationBundle) (hz : B.SmoothConfig 1 z) :
    Continuous (q.kineticDensity B z) :=
  continuousOn_univ.mp (continuousOn_kinW uniqueDiffOnLeaves_univ (fun x _ => hB x) hq (fun x _ => hz x))

public theorem continuousOn_kinW_fam {T : Type} [TopologicalSpace T] [Space T]
    {r : T → Equation X} {w : T → Configuration X} (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularOn ⊤ s)
    (hr : Equation.RegularFamilyOn B.rotationBundle r s) (hw : B.ConfigFamilyOn 1 w s) :
    ContinuousOn (fun p : T × X => (r p.1).kinW B (w p.1) s p.2) (Set.univ ×ˢ s) := by
  rw [univ_prod]
  refine cont (fun p hp => (hr.solder p.1 p.2 hp).2.self_of_nhdsWithin (mem_insert ..))
    (fun p hp => (hr.solder p.1 p.2 hp).1) ?_
  rintro ⟨p, x⟩ hx
  exact Equation.vw_nablaW_fam (q := r) (A := fun u => (w u).A) (v := fun u => (w u).v)
    hx hs (hB x hx) ((hr.alpha p x hx).of_le le_top) ((hw p x hx).1.of_le bot_le)
    (by simpa only [zero_add] using (hw p x hx).2)

public theorem continuous_kineticDensity_fam {T : Type} [TopologicalSpace T] [Space T]
    {r : T → Equation X} {w : T → Configuration X}
    (hB : B.Regular ⊤)
    (hr : Equation.RegularFamily B.rotationBundle r) (hw : B.ConfigFamily 1 w) :
    Continuous (fun p : T × X => (r p.1).kineticDensity B (w p.1) p.2) := by
  simpa only [univ_prod_univ, continuousOn_univ] using
    continuousOn_kinW_fam uniqueDiffOnLeaves_univ (fun x _ => hB x) hr (w := w) (fun p x _ => hw p x)

/-- Energy invariant when backgrounds are intertwined pointwise. -/
theorem kinW_cov {r : Equation X} {u : X → SpinGaugeGroup}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hB : B.RegularOn ⊤ s) (hC : C.RegularOn ⊤ s)
    (hq : q.RegularBackgroundOn B.rotationBundle s) (hz : B.SmoothConfigOn 1 z s)
    (hu : B.SmoothBundleMapWithin C 2 u s x)
    (hθ : r.solderForm x = (SpinGaugeGroup.rotRep (u x)).toContinuousLinearMap ∘L q.solderForm x)
    (hα : r.rotationConnection x = B.rotationBundle.gaugeWithin C.rotationBundle (SpinGaugeGroup.rot ∘ u) q.rotationConnection s x) :
    r.kinW C (B.actWithin C u z s) s x = q.kinW B z s x := by
  have hi := inv_Q hq hx
  have hi' : (r.solderForm x).IsInvertible := by
    rw [hθ]
    exact ContinuousLinearMap.isInvertible_equiv.comp hi
  have hm : r.metric x = q.metric x := by
    ext e e'
    change Gram.std E4 (r.solderForm x e) (r.solderForm x e') = _
    rw [hθ]
    exact OrthogonalAction.iso (SpinGaugeGroup.rot (u x)) (q.solderForm x e) (q.solderForm x e')
  have hn : r.nablaW C (B.actWithin C u z s).A (B.actWithin C u z s).v s x =
      (SpinGaugeGroup.pos (u x)).toContinuousLinearMap ∘L q.nablaW B z.A z.v s x :=
    nablaW_gaugeW hx hs hα ((hB x hx).of_le le_top) ((hC x hx).of_le le_top)
      (hu.of_le (by decide)) (hz x hx).2
  rw [kinW_eq_hom hi', kinW_eq_hom hi, hn, hm, (kineticFrame hi).hom, (kineticFrame hi).hom]
  exact Finset.sum_congr rfl fun i _ => SpinGaugeGroup.inner_pos _ _ _

public theorem kinW_actW {u : X → SpinGaugeGroup}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hB : B.RegularOn ⊤ s) (hC : C.RegularOn ⊤ s)
    (hq : q.RegularBackgroundOn B.rotationBundle s) (hz : B.SmoothConfigOn 1 z s)
    (hu : B.SmoothBundleMapWithin C 2 u s x) :
    (q.frameW B.rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ u) s).kinW C
      (B.actWithin C u z s) s x = q.kinW B z s x :=
  kinW_cov hs hx hB hC hq hz hu rfl rfl

public theorem kineticDensity_act {u : X → SpinGaugeGroup}
    (hB : B.Regular ⊤) (hC : C.Regular ⊤)
    (hq : q.RegularBackground B.rotationBundle) (hz : B.SmoothConfig 1 z)
    (hu : B.SmoothBundleMap C 2 u) :
    (q.frame B.rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ u)).kineticDensity C
      (B.act C u z) x = q.kineticDensity B z x :=
  kinW_actW uniqueDiffOnLeaves_univ (mem_univ _) (fun y _ => hB y) (fun y _ => hC y)
    hq (fun y _ => hz y) (hu x)

public theorem kinW_actW_gauge {u : X → SpinGaugeGroup}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hB : B.RegularOn ⊤ s) (hC : C.RegularOn ⊤ s)
    (hBC : B.rotationBundle = C.rotationBundle)
    (hq : q.RegularBackgroundOn B.rotationBundle s) (hz : B.SmoothConfigOn 1 z s)
    (hu : B.SmoothBundleMapOn C 2 u s) (hr : ∀ y ∈ s, SpinGaugeGroup.rot (u y) = 1) :
    q.kinW C (B.actWithin C u z s) s x = q.kinW B z s x :=
  kinW_cov hs hx hB hC hq hz (hu x hx) (vertical_θ (hr x hx))
    (vertical_α hx hBC (mem_of_superset self_mem_nhdsWithin (fun y => hr y)))

public theorem kineticDensity_act_gauge {u : X → SpinGaugeGroup}
    (hB : B.Regular ⊤) (hC : C.Regular ⊤)
    (hBC : B.rotationBundle = C.rotationBundle)
    (hq : q.RegularBackground B.rotationBundle) (hz : B.SmoothConfig 1 z)
    (hu : B.Gauge C 2 u) :
    q.kineticDensity C (B.act C u z) x = q.kineticDensity B z x :=
  kinW_actW_gauge uniqueDiffOnLeaves_univ (mem_univ _) (fun y _ => hB y) (fun y _ => hC y)
    hBC hq (fun y _ => hz y) (fun y _ => hu.1 y) (fun y _ => hu.2 y)

variable {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F] [FiniteDimensional ℝ F]
  [RegularModel Y ⊤]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
public theorem kinW_pullW {f : Y → X} {y : Y} {t : Set Y}
    (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t) (hy : y ∈ t) (hm : Set.MapsTo f t s)
    (hf : SmoothOn 2 f t)
    (hi : (diffWithin f t y).IsInvertible)
    (_hB : B.RegularOn ⊤ s) (hq : q.RegularBackgroundOn B.rotationBundle s)
    (hz : B.SmoothConfigOn 1 z s) :
    (q.pullW f t).kinW (B.pull f) (z.pullW f t) t y =
      q.kinW B z s (f y) := by
  have hn : (q.pullW f t).nablaW (B.pull f) (z.pullW f t).A (z.pullW f t).v t y =
      q.nablaW B z.A z.v s (f y) ∘L diffWithin f t y :=
    nablaW_pullW hy ht hs ((hf y hy).of_le (by decide)) hm (hz _ (hm hy)).2
  have hj := inv_Q hq (hm hy)
  have hf' (i) : diffWithin f t y ((q.pullW f t).solderForm.frame y i) = q.solderForm.frame (f y) i :=
    hj.injective (((hj.comp hi).self_apply_inverse (Rn.basis 4 i)).trans
      (hj.self_apply_inverse _).symm)
  simp only [kinW, hn, ContinuousLinearMap.comp_apply, hf']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
public theorem kineticDensity_pull {f : Y → X} {y : Y}
    (hf : Smooth 2 f)
    (hi : (diff f y).IsInvertible)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hz : B.SmoothConfig 1 z) :
    (q.pull f).kineticDensity (B.pull f) (z.pull f) y =
      q.kineticDensity B z (f y) :=
  kinW_pullW uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (mem_univ _) (mapsTo_univ _ _) (fun y _ => hf y) hi
    (fun x _ => hB x) hq (fun x _ => hz x)

end Yamabe.Monopole.Equation

end OAI
