module

public import OAI.Yamabe.Localization.CurvatureProfiles
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.EquationPullbackDef
public import OAI.Yamabe.Uhlenbeck.LocalCompactnessDefs
public import OAI.Yamabe.Manifolds.ParameterDomains
public import OAI.Yamabe.Manifolds.Bundle.Isometries
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.EquationLocal
import OAI.Yamabe.Monopole.EquationRegular
import OAI.Yamabe.Uhlenbeck.Augmented
import OAI.Yamabe.Uhlenbeck.LocalCompactness
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.ConnectionSlice
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.ChiralAction
import OAI.Yamabe.Monopole.DualityActionLaws

namespace OAI

/-!
# Regularity via zoom and local compactness
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy.CoreEstimates

/-!
## Continuity and slicing of curvature size
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {x : X}

theorem continuous_curv (hq : q.RegularBackground B.rotationBundle) (hB : B.RegularAt ⊤ x)
    (hp : B.selfDualForms.Isometric) (hm : B.antiSelfDualForms.Isometric) (hz : B.SmoothConfigAt ⊤ z x) :
    ContinuousAt (fun y => ‖q.Fplus B z.A y‖) x ∧
      ContinuousAt (fun y => ‖q.Fminus B z.A y‖) x := by
  have hs := hq.solder x (mem_univ _)
  exact
    ⟨Bundle.SmoothSectionAt.continuous_norm (Equation.vw_FplusWithin (mem_univ _) uniqueDiffOnLeaves_univ hB hs hz.1) hp,
     Bundle.SmoothSectionAt.continuous_norm (Equation.vw_FminusWithin (mem_univ _) uniqueDiffOnLeaves_univ hB hs hz.1) hm⟩

theorem continuous_flat (hq : q.RegularBackground 1)
    (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfigAt ⊤ z x) :
    ContinuousAt (curv q 1 z) x ∧ ContinuousAt (fun y => ‖q.Fminus 1 z.A y‖) x := by
  obtain ⟨hp, hm⟩ := continuous_curv (q := q)
    (by rwa [Bundle.rotationBundle, Bundle.push_one]) (Bundle.regular_one _)
    (by rw [Bundle.selfDualForms, Bundle.push_one]; exact Bundle.isometric_one)
    (by rw [Bundle.antiSelfDualForms, Bundle.push_one]; exact Bundle.isometric_one) hz
  exact ⟨hp.add hm, hm⟩

omit [FiniteDimensional ℝ E]
theorem curv_congr {z' : Configuration X} (h : z =ᶠ[𝓝 x] z') :
    curv q B z x = curv q B z' x := by
  have he : z.A =ᶠ[𝓝[univ] x] z'.A :=
    (h.filter_mono nhdsWithin_le_nhds).mono fun _ => congrArg Prod.fst
  exact congrArg₂ (fun a b => ‖a‖ + ‖b‖)
    (Equation.FplusWithin_congr (mem_univ _) .rfl rfl he)
    (Equation.FminusWithin_congr (mem_univ _) .rfl rfl he)

omit [RegularModel X ⊤]
theorem curv_pack {I : Type} [TopologicalSpace I] (p : Param I)
    (r : Param I → Equation X) (w : Configuration (Param I × X)) :
    curv (Equation.pack r) 1 w (p, x) = curv (r p) 1 (w ∘ Prod.mk p) x :=
  congrArg (fun A =>
    ‖DualityComponents.plusVia ((r p).solderForm x) A‖ + ‖DualityComponents.minusVia ((r p).solderForm x) A‖)
    ((1 : Bundle _ SpinGaugeGroup).adjointGaugeBundle.curvatureWithin_slice w.A univ p x)

end

/-!
## Constant metric scaling and solutions

We reset a coframe to the identity. At points where it was `r` times
identity, this preserves solutions provided we scale the curvature
prescription by `r²`. No change of spinor, connection, or bundle is
needed.
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances

def reset (q : Equation E4) (r : ℝ) : Equation E4 where
  solderForm _ := .id ℝ E4
  rotationConnection := q.rotationConnection
  prescription x v := r ^ 2 • q.prescription x v

variable {q : Equation E4} {r : ℝ} {x : E4}

lemma inv_dilate (hr : r ≠ 0) : (r • ContinuousLinearMap.id ℝ E4).IsInvertible :=
  ⟨(Units.mk0 r hr) • ContinuousLinearEquiv.refl ℝ E4, rfl⟩

private lemma pull_dilate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (S : E4 →L[ℝ] E4) (a : Alternating E4 V 2) :
    Alternating.pull (r • S) a = r ^ 2 • Alternating.pull S a := by
  ext v
  change a (fun i => r • S (v i)) = r ^ 2 • a (S ∘ v)
  simpa using a.map_smul_univ (fun _ => r) (S ∘ v)

variable (hr : r ≠ 0) (he : q.solderForm x = r • ContinuousLinearMap.id ℝ E4)
include hr he

private lemma reset_inv : ((reset q r).solderForm x).inverse = r • (q.solderForm x).inverse := by
  rw [he]
  exact ContinuousLinearMap.inverse_id.trans (inv_dilate hr).self_comp_inverse.symm

variable {B : Bundle E4 SpinGaugeGroup} {z : Configuration E4}

private lemma reset_plus :
    (reset q r).FplusWithin B z.A univ x = r ^ 2 • q.FplusWithin B z.A univ x := by
  unfold Equation.FplusWithin Solder.sd
  rw [DualityComponents.plusVia_apply, DualityComponents.plusVia_apply, reset_inv hr he, pull_dilate, map_smul]

private lemma reset_minus :
    (reset q r).FminusWithin B z.A univ x = r ^ 2 • q.FminusWithin B z.A univ x := by
  unfold Equation.FminusWithin Solder.asd
  rw [DualityComponents.minusVia_apply, DualityComponents.minusVia_apply, reset_inv hr he, pull_dilate, map_smul]

private lemma reset_dirac :
    (reset q r).diracWithin B z.A z.v univ x = r • q.diracWithin B z.A z.v univ x := by
  unfold Equation.diracWithin Dirac.operatorWithin
  rw [Dirac.contract_apply, Dirac.contract_apply, reset_inv hr he,
    ContinuousLinearMap.comp_smul, map_smul]
  rfl

theorem CurvatureRealization.resetting {L d : ℝ} (h : CurvatureRealization L q B z x d) :
    CurvatureRealization L (reset q r) B z x (d * r ^ 2) := by
  refine ⟨h.smooth, ?_, h.bv, ?_⟩
  · obtain ⟨hf, hd⟩ := (Equation.operatorWithin_eq_zero ..).mp h.op
    apply (Equation.operatorWithin_eq_zero ..).mpr
    rw [reset_plus hr he, hf, reset_dirac hr he, hd, smul_zero]
    exact ⟨rfl, rfl⟩
  · rw [← h.curv_eq]
    unfold curv Equation.Fplus Equation.Fminus
    rw [reset_plus hr he, reset_minus hr he, norm_smul, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _), ← mul_add, mul_comm]

end

/-!
## Pointwise transfer of curvature cost density
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {L d : ℝ}

section Pull

variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Y ⊤]
variable {f : Y → X} {x : Y} (hf : SmoothAt ⊤ f x) (hb : (diff f x).IsInvertible)
include hf hb

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma CurvatureRealization.pull (h : CurvatureRealization L q B z (f x) d)
    (hB₀ : B.RegularAt ⊤ (f x)) :
    CurvatureRealization L (q.pull f) (B.pull f) (z.pull f) x d := by
  have hs : SmoothWithin 2 f univ x := hf.of_le le_top
  have hB : B.RegularWithin 2 univ (f x) := hB₀.of_le le_top
  have hz : B.SmoothConfigWithin 1 z univ (f x) := h.smooth.of_le le_top
  refine ⟨h.smooth.pull hf (hB₀.of_le le_top), ?_, h.bv, ?_⟩
  · exact (Equation.operatorWithin_pullW (q := q) (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hs (mapsTo_univ _ _)
      hb hB hz).trans h.op
  · rw [← h.curv_eq]
    exact congrArg₂ (fun a b => ‖a‖ + ‖b‖)
      (Equation.FplusWithin_pullW (q := q) (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hs (mapsTo_univ _ _)
        hb hB hz.A)
      (Equation.FminusWithin_pullW (q := q) (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hs (mapsTo_univ _ _)
        hb hB hz.A)

end Pull

variable {x : X} {C : Bundle X SpinGaugeGroup} {k : X → SpinGaugeGroup} {r : Equation X}

omit [FiniteDimensional ℝ E] in
lemma curv_act (hB₀ : B.RegularAt ⊤ x) (hC : C.RegularAt ⊤ x) (hk : B.SmoothBundleMapAt C ⊤ k x)
    (hθ : r.solderForm x = (SpinGaugeGroup.rotRep (k x)).toContinuousLinearMap ∘L q.solderForm x)
    (hs : B.SmoothConfigAt ⊤ z x) :
    curv r C (B.act C k z) x = curv q B z x := by
  have hB : B.RegularWithin 2 univ x := hB₀.of_le le_top
  have hC' : C.RegularWithin 2 univ x := hC.of_le le_top
  have hk' : B.SmoothBundleMapWithin C 2 k univ x := hk.of_le le_top
  have hz : B.SmoothConfigWithin 1 z univ x := hs.of_le le_top
  refine (congrArg₂ (fun a b => ‖a‖ + ‖b‖)
    (Equation.FplusWithin_gaugeW (mem_univ _) uniqueDiffOnLeaves_univ hθ hB hC' hk' hz.A)
    (Equation.FminusWithin_gaugeW (mem_univ _) uniqueDiffOnLeaves_univ hθ hB hC' hk' hz.A)).trans ?_
  rw [SpinGaugeGroup.norm_selfDual, SpinGaugeGroup.norm_antiSelfDual]
  rfl

omit [FiniteDimensional ℝ E] in
lemma CurvatureRealization.act (h : CurvatureRealization L q B z x d) (hB₀ : B.RegularAt ⊤ x)
    (hrx : Prescription.GaugeEquivariant SpinGaugeGroup.pos SpinGaugeGroup.selfDual (q.prescription x))
    (hC : C.RegularAt ⊤ x) (hk : B.SmoothBundleMapAt C ⊤ k x)
    {s : Set X} (hx : x ∈ s) (hr : r.AgreesOn (q.frame B.rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ k)) s) :
    CurvatureRealization L r C (B.act C k z) x d := by
  refine ⟨h.smooth.act hB₀ hC hk, ?_, ?_,
    (curv_act (q := q) hB₀ hC hk (hr.theta hx) h.smooth).trans h.curv_eq⟩
  · refine (Equation.operatorWithin_gaugeW (q := q) (r := r) (k := k)
      (mem_univ _) uniqueDiffOnLeaves_univ (hr.theta hx) (hr.alpha hx)
      hrx (hB₀.of_le le_top) (hC.of_le le_top) (hk.of_le le_top)
      (hr.prescription hx) (h.smooth.of_le le_top)).trans ?_
    change SpinGaugeGroup.out (k x) (q.operator B z x) = _
    rw [h.op, map_zero]
  · exact (SpinGaugeGroup.norm_pos (k x) (z.v x)).le.trans h.bv

end

/-!
## Curvature-size witnesses and the PDE local compactness interface
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances
open Uhlenbeck

abbrev trivialRepresentation : SpinGaugeGroup →G (ℝ ≃L[ℝ] ℝ) := SmoothGroupHom.trivialGL _ _

variable {L : ℝ} {q : Equation E4} {z : Configuration E4}

lemma cell (hL : 0 ≤ L) (hq : q.RegularBackground 1)
    (flat : ∀ x, q.solderForm x = .id ℝ E4)
    {d : E4 → ℝ} (h : ∀ x ∈ unit, CurvatureRealization L q 1 z x (d x))
    {ε : ℝ} (hl : SmallEnergy unit (fun x => d x ^ 2) ε) :
    LocalCompactness.SmallEnergySolution trivialRepresentation ε L (AugmentedEquation.plain q) 1 z 0 unit := by
  have hs : IsOpen unit := Metric.isOpen_ball
  have hr : (1 : Bundle E4 SpinGaugeGroup).rotationBundle = 1 := Bundle.push_one _
  have hB : (1 : Bundle E4 SpinGaugeGroup).Regular ⊤ := Bundle.regular_one
  refine ⟨hr, AugmentedEquation.solves_plain hs hB.regularOn
    (by rw [hr]; exact hq.goodOn Bundle.regular_one (uniqueDiffOnLeaves_of_isOpen hs))
    (fun x hx => ⟨Bundle.SmoothConnectionAt.smoothConnectionWithin (h x hx).smooth.1 hx (uniqueDiffOnLeaves_of_isOpen hs)
      (by rw [Bundle.adjointGaugeBundle, Bundle.push_one]; exact Bundle.regular_one _), Bundle.SmoothSectionAt.smoothSectionWithin (h x hx).smooth.2⟩)
    (fun x hx => (h x hx).op),
    fun x hx => (h x hx).bv, fun _ _ => (norm_zero).le.trans hL, ?_⟩
  have he : q.metric = fun _ => Gram.std E4 := by
    funext x
    rw [Equation.metric, Solder.metric, flat]
    rfl
  intro K hK hsub
  change ∫ x in K, ‖q.Fminus 1 z.A x‖ ^ 2 ∂q.metric.volumeMeasure ≤ _
  rw [he, Riemannian.volumeMeasure_std]
  refine hl.bound_of_le (fun x hx =>
    ((continuous_flat hq (h x hx).smooth).2.pow 2).continuousWithinAt)
    ?_ K hK hsub
  intro x hx
  rw [← (h x hx).curv_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) _

lemma gauge_curv {x : E4} {d : ℝ} (h : CurvatureRealization L q 1 z x d)
    {s : Set E4} {k : E4 → SpinGaugeGroup} {z' : Configuration E4} {y' : E4 → ℝ}
    (hg : LocalCompactness.InGauge trivialRepresentation 1 z 0 k z' y' s) (hs : s ∈ 𝓝 x) :
    curv q 1 z' x = d := by
  rw [curv_congr (hg.conf.symm.eventuallyEq_of_mem hs),
      curv_act (Bundle.regular_one _) (Bundle.regular_one _) ((hg.iso x (mem_of_mem_nhds hs)).smoothBundleMapAt hs) _ h.smooth,
      h.curv_eq]
  change q.solderForm x = (SO4.gl (SpinGaugeGroup.rot (k x))).toContinuousLinearMap ∘L _
  rw [hg.rot, map_one]
  rfl

end

/-!
## Unit-ball compactness for curvature sizes
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances
open Uhlenbeck

private theorem cloud (U : Ultrafilter ℕ) (q : FilterLimit U.toFilter → Equation E4)
    (hq : Equation.RegularFamily 1 q) (flat : ∀ p x, (q p).solderForm x = .id ℝ E4)
    {L : ℝ} (hL : 0 ≤ L) (d : ℕ → E4 → ℝ)
    (hd : ∀ᶠ i in (U : Filter ℕ), cand L (q (.at i)) unit (d i) ∧
      SmallEnergy unit (fun x => d i x ^ 2) (LocalCompactness.eps trivialRepresentation)) :
    ∃ D, Tendsto (fun y => d y.1 y.2) ((U : Filter ℕ) ×ˢ 𝓝 0) (𝓝 D) := by
  let z (i : ℕ) : Configuration E4 := Classical.epsilon fun w =>
    ∀ x ∈ unit, CurvatureRealization L (q (.at i)) 1 w x (d i x)
  have hz : ∀ᶠ i in (U : Filter ℕ),
      ∀ x ∈ unit, CurvatureRealization L (q (.at i)) 1 (z i) x (d i x) :=
    hd.mono fun _ h => Classical.epsilon_spec h.1

  have pack : (Equation.pack q).RegularBackground 1 := (Equation.regularBackground_pack_iff Bundle.regular_one).mpr hq
  have aug := AugmentedEquation.goodOn_plain isOpen_univ (Bundle.regular_one.regularOn) pack
  have inp : ∀ᶠ i in (U : Filter ℕ),
      LocalCompactness.SmallEnergySolution trivialRepresentation (LocalCompactness.eps trivialRepresentation) L
        ((AugmentedEquation.plain (Equation.pack q)).slice (.at i)) 1 (z i) 0 unit := by
    filter_upwards [hd, hz] with i hi h
    exact cell hL (hq.apply _ Bundle.regular_one) (flat _) h hi.2
  obtain ⟨r, w, y, k, hr, hu, hw, -, hg⟩ :=
    (LocalCompactness.estimates trivialRepresentation).cloud U (fun _ _ => rfl)
      univ_mem aug (flat _ _) one_pos inp
  have lim := (FilterLimit.continuousAt_limitPoint_prod.mp (continuous_flat pack hw).1).2
  refine ⟨_, lim.congr' ?_⟩
  filter_upwards [prod_mem_prod (hz.and hg) (Metric.ball_mem_nhds 0 hr)] with a ha
  obtain ⟨⟨h, hg⟩, hx⟩ := ha
  exact (curv_pack ..).trans
    (gauge_curv (h _ (Metric.ball_subset_ball hu hx))
      hg (Metric.isOpen_ball.mem_nhds hx))

variable {P : Type} [TopologicalSpace P] [Space P] [ParamTarget P]

theorem bounded {q : P → Equation E4} (hq : Equation.RegularFamily 1 q)
    (flat : ∀ p x, (q p).solderForm x = .id ℝ E4) {L : ℝ} (hL : 0 ≤ L) :
    Bounded (cand L ∘ q) := by
  refine ⟨_, (LocalCompactness.estimates trivialRepresentation).pos, ?_⟩
  intro U p p0 d hp hd
  exact cloud U (q ∘ FilterLimit.extend p p0)
    (hq.comp (smooth_from_param (FilterLimit.continuous_extend.mpr hp)) Bundle.regular_one)
    (fun _ => flat _) hL d hd

end

/-!
## Scaling and regularity on balls

The zoomed family pulls back by the dilation and normalizes the coframe,
via `reset`. The coefficients extend smoothly through scale zero.
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances

private def rescaled (q : Equation E4) (w : E4) (r : ℝ) :=
  reset (q.pull (zoom w r)) r

private theorem diff_zoom (w : E4) (r : ℝ) (x : E4) :
    diff (zoom w r) x = r • ContinuousLinearMap.id ℝ E4 :=
  (diff_selfModel ..).trans (zoom_deriv w r x).fderiv

private theorem alpha_zoom (q : Equation E4) (w : E4) (r : ℝ) (x : E4) :
    (rescaled q w r).rotationConnection x = r • q.rotationConnection (zoom w r x) := by
  change q.rotationConnection _ ∘L diff (zoom w r) x = _
  rw [diff_zoom, ContinuousLinearMap.comp_smul]
  rfl

private theorem rescale_cand {q : Equation E4}
    (flat : ∀ x, q.solderForm x = .id ℝ E4) {w : E4} {r L : ℝ} (hr : 0 < r)
    {d : E4 → ℝ} (h : cand L q (Metric.ball w r) d) :
    cand L (rescaled q w r) unit (fun x => d (zoom w r x) * r ^ 2) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z.pull (zoom w r), ?_⟩
  intro x hx
  have hs : SmoothAt ⊤ (zoom w r) x := smoothAt_const.add (smoothAt_const.smul smoothAt_id)
  refine ((hz _ (zoom_maps w hr hx)).pull hs
    (by rw [diff_zoom]; exact inv_dilate hr.ne') (Bundle.regular_one _)).resetting hr.ne' ?_
  change q.solderForm _ ∘L diff (zoom w r) x = _
  rw [flat, diff_zoom]
  rfl

variable {P : Type} [TopologicalSpace P] [Space P] {q : P → Equation E4}

private theorem rescale_good (hq : Equation.RegularFamily 1 q)
    (flat : ∀ p x, (q p).solderForm x = .id ℝ E4) :
    Equation.RegularFamily 1 (fun p : P × E4 × ℝ => rescaled (q p.1) p.2.1 p.2.2) := by
  let r (y : (P × E4 × ℝ) × E4) := y.1.2.2
  have hr : Smooth ⊤ r := smooth_fst.snd.snd
  let f (y : (P × E4 × ℝ) × E4) := (y.1.1, zoom y.1.2.1 (r y) y.2)
  have hf : Smooth ⊤ f :=
    smooth_fst.fst.prodMk (smooth_fst.snd.fst.add (hr.smul smooth_snd))
  constructor
  · have hc : Equation.RegularFamily 1 (fun p : P × E4 × ℝ => q p.1) :=
      hq.comp smooth_fst Bundle.regular_one
    convert hc.solder using 1
    funext p x
    exact (flat _ _).symm
  · intro p x _
    have h := Bundle.connectionFamilyWithin_one_iff.mp (hq.alpha (f (p, x)).1 (f (p, x)).2 (mem_univ _))
    apply Bundle.connectionFamilyWithin_one_iff.mpr
    simp only [tangentBundle_self] at h
    simp only [tangentBundle_self, alpha_zoom]
    exact Bundle.SmoothSectionWithin.smul (hr (p, x)) (Bundle.SmoothSectionWithin.pull (p := f) (y := (p, x)) h (hf (p, x)) (fun _ _ => trivial))
  · constructor
    · intro y _ g v
      exact (congrArg ((r y ^ 2) • ·)
        (hq.prescription.eqv (f y) trivial g v)).trans (map_smul _ _ _).symm
    · intro y _
      exact ((hq.prescription.smooth (f y) trivial).pull (hf y) (fun _ _ => trivial)).smul_left
        (SmoothWithin.pow (hr y) 2)

theorem regular [ParamTarget P] (hq : Equation.RegularFamily 1 q)
    (flat : ∀ p x, (q p).solderForm x = .id ℝ E4) {L : ℝ} (hL : 0 ≤ L) :
    ScaleInvariantEstimate (cand L ∘ q) :=
  (bounded (rescale_good hq flat) (fun _ _ => rfl) hL).regular
    (fun p _ _ _ hr => rescale_cand (flat p) hr)

end

end Yamabe.Localization.Holonomy.CoreEstimates

end

end OAI
