module

public import OAI.Yamabe.Localization.CurvatureProfiles
public import OAI.Yamabe.Localization.RescaledRegularity
public import OAI.Yamabe.Localization.CoreSweeps
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Localization.EnergyHypotheses
public import OAI.Yamabe.Localization.PhysicalCore
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Manifolds.Bundle.SectionNorm
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Localization.SmoothSystems
import OAI.Yamabe.Localization.EquationNaturality
import OAI.Yamabe.Localization.CoreChart
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.Density.MetricMeasure

namespace OAI

/-!
# Curvature cost and sweeps on physical pockets
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy.CoreEstimates

/-!
## The constant solder for the physical coreModel
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances

def coreFrame : Solder E4 E4 := fun _ => .id ℝ E4

theorem coreModel_metric {coreModel : CoreModel} (h : coreModel.Regular) (i : ℝ) :
    coreFrame.metric = (coreModel.model i).g :=
  funext fun w => (h.euclidean i w).symm

theorem coreModel_orient : coreFrame.orient = Orientation.rn 4 := by
  funext w
  change (Fredholm.LinearOrientation.cmap (.id ℝ E4)).symm _ = _
  rw [Fredholm.LinearOrientation.cmap_id]
  exact (Fredholm.SignEquiv.refl (Fredholm.LinearOrientation E4)).symm_apply_apply (Fredholm.LinearOrientation.coordinateOrientation 4)

theorem coreModel_solder : (1 : Bundle E4 SO4).SmoothSolder ⊤ coreFrame := by
  intro x
  refine ⟨?_, Eventually.of_forall fun _ => ⟨.refl ℝ E4, rfl⟩⟩
  rw [tangentBundle_self, Bundle.push_one]
  change SmoothWithin ⊤ coreFrame univ x
  exact smoothWithin_const

end

/-!
## Curvature cost on the core box

Large-parameter bookkeeping: combine scale-independent regularity of a
fixed family with ambient energy control to bound size times squared
sweep length-scale.
-/
section

open MeasureTheory Filter Set Metric Topology
open TorusCap

/-- Regularity estimate adjusted to pocket sweep scale and available energy. -/
def SweepBounds (q : ℝ → CurvatureProfiles) (c C L η R : ℝ) : Prop :=
  ∀ {h : ℝ} {M : TangentialFrame}, Scale c C h M →
    ∀ i ∈ Icc (0 : ℝ) 1, ∀ w ∈ box c C h, ∀ d : E4 → ℝ,
      q i (ball w (step c C * h)) d →
      SmallEnergy (ball w (step c C * h)) (fun x => d x ^ 2) (leakage L R) →
      d w * (4*(C*h))^2 ≤ η

theorem ScaleInvariantEstimate.budget {q : ℝ → CurvatureProfiles} (h : ScaleInvariantEstimate q)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (L : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, SweepBounds q c C L η R := by
  have hs := step_pos hc hC
  obtain ⟨ε, hε, he⟩ := h (isCompact_Icc (a := 0) (b := 1))
    (isCompact_closedBall 0 (10*C))
    (by positivity : 0 < η / (4*C / step c C)^2)
  filter_upwards [(leakage_limit L).eventually (Iic_mem_nhds hε)] with R hR

  intro h M s i hi w hw d hd hl
  have est := he i hi w (by simpa using hw.1)
    _ ⟨s.radius_pos, s.radius_le.trans (by linarith [s.cLt])⟩ d hd (hl.weaken hR)
  rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow] at est
  rwa [show step c C * h * (4*C / step c C) = 4*(C*h) by field_simp] at est

theorem SweepBounds.cost {q : ℝ → CurvatureProfiles} {c C L η R : ℝ}
    (hb : SweepBounds q c C L η R)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {sd asd χ : X → ℝ}
    (hd : DensityBounds μ sd asd χ L R)
    {h : ℝ} {M : TangentialFrame} (s : Scale c C h M)
    {inc : DiskBundle → X} (hinc : Function.Injective inc)
    {i : ℝ} (hi : i ∈ Icc 0 1)
    (f : E4 → X) (hf : f = inc ∘ coreMap M)
    (hc : ContinuousOn f (tube c))
    (hcv : ∀ U, IsOpen U → U ⊆ tube c → InjOn f U →
      ∀ K, IsCompact K → K ⊆ U → ∀ D : X → ℝ,
      ∫ x in f '' K, D x ∂μ = ∫ y in K, D (f y))
    (cold : (∀ y ∈ tube c, χ (f y) = 0) ∨ h ≤ Real.exp (-R / 2))
    (hq : ∀ U, IsOpen U → U ⊆ tube c → q i U (fun w => sd (f w) + asd (f w))) :
    ∀ w ∈ box c C h, (sd (f w) + asd (f w)) * (4*(C*h))^2 ≤ η := by
  intro w hw
  have sub := s.ball_tube hw
  have inj : InjOn f (ball w (step c C * h)) := by
    rw [hf]; exact hinc.injOn.comp (s.ball_inj hw) (mapsTo_univ _ _)

  have step_le : step c C ≤ 1 :=
    (div_le_one (mul_pos (by norm_num) s.CPos)).mpr (by linarith [s.constant_ge_one, s.cLt])
  exact hb s i hi w hw _ (hq _ isOpen_ball sub)
    (hd.smallEnergy s.radius_pos (hc.mono sub)
      (hcv _ isOpen_ball sub inj)
      (cold.imp (fun h y hy => h y (sub hy))
        (le_trans (mul_le_of_le_one_left s.hPos.le step_le)))
      (fun _ _ => rfl))

end

/-!
## Physical run

Unpack a witness to the pocket geometry. Apply core sweeps and bookkeeping.
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole

variable {X : MeasuredManifold.{0} E4}

/-- Witnesses to a physical pocket, at one instant in the path. -/
structure CoreEmbedding (coreModel : CoreModel) (R : ℝ) (hot : Prop) (o : Orientation X)
    (b : HybridGeometry X)
    (j : DiskBundle → X) (h : ℝ) where
  good : coreModel.Regular
  i : ℝ
  M : TangentialFrame
  range : i ∈ Icc 0 1
  active : i ≠ 0 → hot ∧ h ≤ Real.exp (-R / 2)
  scale : Scale coreModel.radiusFactor coreModel.regularityConstant h M
  sa (w) : w ∈ tube coreModel.radiusFactor → SmoothAt ⊤ (j ∘ coreMap M) w
  pos (w) : w ∈ tube coreModel.radiusFactor →
    (Fredholm.LinearOrientation.coordinateOrientation 4).Pos (o (j (coreMap M w))) (diff (j ∘ coreMap M) w)
  model (w) : w ∈ tube coreModel.radiusFactor →
    (coreModel.model i).MatchesAt b (j ∘ coreMap M) w

variable {coreModel : CoreModel} {R h : ℝ} {hot : Prop} {o : Orientation X} {b : HybridGeometry X} {j : DiskBundle → X}

theorem run (good : coreModel.Regular) (p : RescaledCore coreModel R hot o b j h) :
    Nonempty (CoreEmbedding coreModel R hot o b j h) := by
  obtain ⟨hh, i, hi, ha, M, upper, lower, pr⟩ := p
  exact ⟨good, i, M, hi, ha,
    ⟨good.radius.1, good.radius.2, good.constant, hh.1, hh.2, upper, lower⟩,
    fun w hw => (pr w hw).1, fun w hw => (pr w hw).2.1, fun w hw => (pr w hw).2.2⟩

namespace CoreEmbedding

variable (s : CoreEmbedding coreModel R hot o b j h)

abbrev f := j ∘ coreMap s.M

theorem isometry {g : Riemannian X} (hg : g = b.g) {w} (hw : w ∈ tube coreModel.radiusFactor) :
    (g (s.f w)).pull (diff s.f w) = Gram.std E4 := by
  rw [hg, ← (s.model w hw).g, s.good.euclidean]

theorem vanishing_cutoff :
    (∀ w ∈ tube coreModel.radiusFactor, b.energyCutoff (s.f w) = 0) ∨ h ≤ Real.exp (-R / 2) := by
  by_cases hi : s.i = 0
  · left
    intro w hw
    apply HybridGeometry.energyCutoff_zero
    rw [← (s.model w hw).σ, hi, s.good.cutoff_zero]
    norm_num
  · right
    exact (s.active hi).2

theorem saCore {w} (hw : w ∈ tube coreModel.radiusFactor) : SmoothAt ⊤ (coreMap s.M) w :=
  coreMap_sa s.M (tube_mono s.good.radius.2.le hw)

open scoped RealInnerProductSpace

theorem speed {θ : Solder X E4} (hg : θ.metric = b.g) (hj : Smooth ⊤ j)
    (r : DiskBundle → SO4) (w) (hw : w ∈ tube coreModel.radiusFactor) (v : E4) :
    ‖(Solder.rotate r (θ.pull j)).pull (coreMap s.M) w v‖ = ‖v‖ := by
  have raw : ‖θ (s.f w) (diff s.f w v)‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    exact congrArg (fun g : Gram E4 => g v v) (s.isometry hg hw)
  unfold f at raw
  rw [diff_comp ((hj _).of_le le_top) ((s.saCore hw).of_le le_top)] at raw
  exact ((SO4.val (r (coreMap s.M w))).norm_map _).trans raw

open MeasureTheory

theorem boundedHomotopies [CompactSpace X]
    {q : ℝ → CurvatureProfiles} {L η : ℝ} (hb : SweepBounds q coreModel.radiusFactor coreModel.regularityConstant L η R)
    {μ : Measure X} [IsFiniteMeasure μ] {sd asd : X → ℝ}
    (hd : DensityBounds μ sd asd b.energyCutoff L R) (nn : ∀ x, 0 ≤ sd x + asd x)
    {θ : Solder X E4} (hg : θ.metric = b.g)
    (hj : Smooth ⊤ j) (inj : Function.Injective j)
    (hcv : ∀ U, IsOpen U → U ⊆ tube coreModel.radiusFactor → InjOn s.f U →
      ∀ K, IsCompact K → K ⊆ U → ∀ D : X → ℝ,
      ∫ x in s.f '' K, D x ∂μ = ∫ y in K, D (s.f y))
    (hq : ∀ U, IsOpen U → U ⊆ tube coreModel.radiusFactor →
      q s.i U (fun w => sd (s.f w) + asd (s.f w)))
    (r : DiskBundle → SO4) :
    BoundedHomotopies .old (coreModel.radiusFactor*h/2) (Solder.rotate r (θ.pull j))
      (fun x => sd (j x) + asd (j x)) η :=
  s.scale.boundedHomotopies (fun _ hw => (s.saCore hw).smoothWithin) (s.speed hg hj r) (fun _ => nn _)
    (hb.cost hd s.scale inj s.range s.f rfl
      (fun w hw => (s.sa w hw).continuousAt.continuousWithinAt) hcv s.vanishing_cutoff hq)

end CoreEmbedding

end

/-!
## Matched equations imply Euclidean candidacy

A match gives a rotational frame change. Using any combined frame provided
on this chart (later pulled from the cap), we lift the rotational frame to a
combined one; then transfer the solution and pointwise density.
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]

variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {p : Equation E4}
  {f : E4 → X} {s : Set E4} {u : E4 → SO4}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private theorem frame_open (hs : IsOpen s) :
    ((q.pullW f s).frameW (B.rotationBundle.pull f) 1 u s).AgreesOn
      ((q.pull f).frame (B.rotationBundle.pull f) 1 u) s := by
  constructor
  · intro x hx
    have he := diffWithin_of_mem (f := f) (hs.mem_nhds hx)
    exact congrArg (fun d => (SO4.gl (u x)).toContinuousLinearMap ∘L (q.solderForm (f x) ∘L d)) he
  · intro x hx
    have he : (q.pullW f s).rotationConnection x = (q.pull f).rotationConnection x :=
      congrArg (fun d => q.rotationConnection (f x) ∘L d) (diffWithin_of_mem f (hs.mem_nhds hx))
    exact (Bundle.gaugeWithin_congr_right he).trans (Bundle.gaugeWithin_of_mem_nhds (hs.mem_nhds hx))
  · intro x hx; rfl

omit [FiniteDimensional ℝ E] in
theorem match_cand (hs : IsOpen s) (hf : ∀ x ∈ s, SmoothAt ⊤ f x)
    (hi : ∀ x ∈ s, (diff f x).IsInvertible)
    {k : E4 → SpinGaugeGroup} (hk : (B.pull f).SmoothBundleMapOn 1 ⊤ k s)
    (hm : ∃ r, (B.rotationBundle.pull f).SmoothBundleMapOn 1 ⊤ r s ∧
      ((q.pullW f s).frameW (B.rotationBundle.pull f) 1 r s).AgreesOn p s)
    (hq : q.RegularBackground B.rotationBundle) (hB : B.Regular ⊤) {L : ℝ} {z : Configuration X}
    (hz : B.SmoothConfig ⊤ z) (hop : q.operator B z = 0) (hv : ∀ x, ‖z.v x‖ ≤ L) :
    cand L p s (curv q B z ∘ f) := by
  obtain ⟨r, hr, hm⟩ := hm
  let w := fun x => SpinGaugeGroup.split (r x * (SpinGaugeGroup.rot (k x))⁻¹) * k x
  have hw : SpinGaugeGroup.rot ∘ w = r := by ext x : 1; simp [w]
  refine ⟨(B.pull f).act 1 w (z.pull f), ?_⟩
  intro x hx
  have ha : (B.pull f).SmoothBundleMapWithin 1 ⊤ w s x := by
    have hh := (hk x hx).push SpinGaugeGroup.rot
    rw [Bundle.push_one] at hh
    have h := ((hr x hx).mul hh.inv).push SpinGaugeGroup.split
    rw [Bundle.push_one] at h
    exact h.mul (hk x hx)
  have hz' : CurvatureRealization L q B z (f x) ((curv q B z ∘ f) x) :=
    ⟨hz _, congrFun hop _, hv _, rfl⟩
  have h := hB (f x)
  refine (hz'.pull (hf x hx) (hi x hx) h).act (h.pull (hf x hx))
    (hq.prescription.eqv _ (mem_univ _)) (Bundle.regular_one _) (ha.smoothBundleMapAt (hs.mem_nhds hx)) hx ?_
  rw [hw, show (1 : Bundle E4 SpinGaugeGroup).rotationBundle = 1 from Bundle.push_one _]
  exact hm.symm.trans (frame_open hs)

end

/-!
## Physical equation match

Use a single fixed smooth Euclidean family across hot and cold stages.
In cold stages synthesis at the fixed tolerance T remains valid despite
the change of ambient tolerance because the local equation is ordinary.
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances
open TorusCap

def micro (coreModel : CoreModel) (A T : ℝ) (i : ℝ) :=
  (coreModel.model i).equation 1 coreFrame A T

def microClass (coreModel : CoreModel) (A T L : ℝ) (i : ℝ) :=
  cand (max L 0) (micro coreModel A T i)

theorem micro_budget {coreModel : CoreModel} (g : coreModel.Regular) (A T L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, SweepBounds (microClass coreModel A T L) coreModel.radiusFactor coreModel.regularityConstant L η R := by
  have hq : Equation.RegularFamily 1 (micro coreModel A T) :=
    g.smooth.equation Bundle.regular_one coreModel_solder (coreModel_metric g) coreModel_orient A smooth_const
  exact ScaleInvariantEstimate.budget (regular hq (fun _ _ => rfl) (le_max_right L 0))
    g.radius.1 (one_pos.trans_le g.constant) L hη

namespace CoreEmbedding

variable {X : MeasuredManifold.{0} E4}
  {coreModel : CoreModel} {R h : ℝ} {hot : Prop} {o : Orientation X} {b : HybridGeometry X}
  {j : DiskBundle → X} (s : CoreEmbedding coreModel R hot o b j h)
  {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {A C t T L ε : ℝ}

theorem micro_associatedEquation (ht : hot → t = T) :
    (coreModel.model s.i).AssociatedEquation (Orientation.rn 4) 1 (micro coreModel A T s.i) A t := by
  have he : micro coreModel A T s.i = (coreModel.model s.i).equation 1 coreFrame A t := by
    unfold micro
    by_cases hi : s.i = 0
    · rw [hi, HybridGeometry.equation_of_σ_zero (funext s.good.cutoff_zero),
        HybridGeometry.equation_of_σ_zero (funext s.good.cutoff_zero)]
    · rw [ht (s.active hi).1]
  rw [he]
  exact (s.good.smooth.good _).associatedEquation Bundle.regular_one coreModel_solder (coreModel_metric s.good _)
    coreModel_orient A t

theorem micro_candidate
    (e : Energy.EstimateHypotheses b o q B z A C t) (ht : hot → t = T)
    (d : Energy.EnergyBounds b q B z L ε)
    {v : DiskBundle → SpinGaugeGroup} (hv : (B.pull j).SmoothBundleMap 1 ⊤ v) :
    ∀ U, IsOpen U → U ⊆ tube coreModel.radiusFactor →
      microClass coreModel A T L s.i U (curv q B z ∘ s.f) := by
  intro U hU hs
  have hf : ∀ w ∈ U, SmoothAt ⊤ s.f w := fun w hw => s.sa w (hs hw)
  have hk : (B.pull s.f).SmoothBundleMapOn 1 ⊤ (v ∘ coreMap s.M) U := fun w hw =>
    ((hv _).pull (s.saCore (hs hw))).smoothBundleMapWithin
  refine match_cand hU hf (fun w hw => (s.pos w (hs hw)).isInvertible)
    hk ?_ e.associatedEquation.good e.bundle e.config e.op (fun x => le_max_of_le_left (d.spin x))
  refine (s.micro_associatedEquation ht).match_frame e.associatedEquation (s.good.smooth.good _) e.base
    Bundle.regular_one (e.bundle.push SpinGaugeGroup.rot) (uniqueDiffOnLeaves_of_isOpen hU)
    (fun w hw => (hf w hw).smoothWithin) ?_ ?_
  · intro w hw
    rw [diffWithin_of_mem s.f (hU.mem_nhds hw)]
    exact s.pos w (hs hw)
  · intro w hw
    rw [diffWithin_of_mem s.f (hU.mem_nhds hw)]
    exact s.model w (hs hw)

end CoreEmbedding

end

/-!
## Producing the trail on physical pockets

Apply the budget in `CoreEmbedding`, using the equation match and curvature energy.
-/
section

open Filter Set Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances
open MeasureTheory TorusCap

variable {X : MeasuredManifold.{0} E4}
  {coreModel : CoreModel} {R h : ℝ} {hot : Prop} {o : Orientation X} {b : HybridGeometry X}
  {j : DiskBundle → X} (s : CoreEmbedding coreModel R hot o b j h)
  {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {A C t T L ε : ℝ}

private theorem image_run {g : Riemannian X} (hg : g = b.g) (U) (hU : IsOpen U)
    (hs : U ⊆ tube coreModel.radiusFactor) (hi : InjOn s.f U)
    (K) (hK : IsCompact K) (hu : K ⊆ U) (D : X → ℝ) :
    ∫ x in s.f '' K, D x ∂g.volumeMeasure = ∫ y in K, D (s.f y) := by
  have hmetric : EqOn (fun _ => Gram.std E4) (g.pullWithin s.f U) U := by
    intro w hw
    rw [Riemannian.pullWithin, diffWithin_of_mem s.f (hU.mem_nhds hw)]
    exact (s.isometry hg (hs hw)).symm
  have cv := Riemannian.cov_isometry rfl (uniqueDiffOnLeaves_of_isOpen hU) hU.measurableSet
    (fun w hw => ((s.sa w (hs hw)).of_le le_top).smoothWithin) hi hmetric
  rw [Riemannian.volumeMeasure_std] at cv
  simpa only [one_smul] using (cv.mono hu hK.measurableSet).integral_image D

variable [CompactSpace X]

omit [CompactSpace X] in
private theorem densityBounds (e : Energy.EstimateHypotheses b o q B z A C t)
    (d : Energy.EnergyBounds b q B z L ε) (hε : ε ≤ Real.exp (-R)) :
    DensityBounds q.metric.volumeMeasure (fun x => ‖q.Fplus B z.A x‖) (fun x => ‖q.Fminus B z.A x‖)
      b.energyCutoff L R := by
  have hc (x) := continuous_curv e.associatedEquation.good (e.bundle x)
    B.isometric_selfDualForms B.isometric_antiSelfDualForms (e.config x)
  exact ⟨continuous_iff_continuousAt.mpr (fun x => (hc x).1),
    continuous_iff_continuousAt.mpr (fun x => (hc x).2),
    e.base.energyCutoff.continuous, b.energyCutoff_le_one, fun x => ⟨norm_nonneg _, d.sd x⟩,
    d.sd_int.trans hε, d.asd.trans hε⟩

theorem old_trail (g : coreModel.Regular) {δ : ℝ}
    (hb : SweepBounds (microClass coreModel A T L) coreModel.radiusFactor coreModel.regularityConstant L δ R)
    (hj : Smooth ⊤ j) (inj : Function.Injective j)
    {v : DiskBundle → SpinGaugeGroup} (hv : (B.pull j).SmoothBundleMap 1 ⊤ v)
    (e : Energy.EstimateHypotheses b o q B z A C t)
    (d : Energy.EnergyBounds b q B z L ε) (hε : ε ≤ Real.exp (-R))
    (ht : hot → t = T) {r : DiskBundle → SO4}
    (hc : CoreHolonomy coreModel R hot o b j (Solder.rotate r (q.solderForm.pull j))) :
    CoreConnection .old o b R j (Solder.rotate r (q.solderForm.pull j)) (curv q B z ∘ j) δ := by
  obtain ⟨h, p, c, hr, valid, connects⟩ := hc
  obtain ⟨s⟩ := run g p
  have rad : c.innerRadius ∈ Ioo 0 1 := by
    rw [hr]
    exact ⟨half_pos (mul_pos g.radius.1 p.1.1),
      by linarith [mul_le_of_le_one_right g.radius.1.le p.1.2, g.radius.2]⟩
  refine ⟨_, c, valid, attached_old (tube_identities.so_ann _) valid connects rad, ?_⟩
  rw [hr]
  have hg : q.metric.SmoothMetric ⊤ := by rw [e.associatedEquation.metric]; exact e.base.g
  have := hg.isLocallyFiniteMeasure
  exact s.boundedHomotopies hb (densityBounds e d hε) (fun _ => curv_nonneg ..) e.associatedEquation.metric
    hj inj (image_run s e.associatedEquation.metric) (s.micro_candidate e ht d hv) r

end

end Yamabe.Localization.Holonomy.CoreEstimates

end

end OAI
