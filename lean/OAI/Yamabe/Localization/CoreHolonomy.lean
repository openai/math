module

public import OAI.Yamabe.Localization.CurvatureProfiles
public import OAI.Yamabe.Localization.CoreSweeps
public import OAI.Yamabe.Monopole.GaugeQuotients
public import OAI.Yamabe.TorusCap.Marking.Marker
public import OAI.Yamabe.Clutching.MarkedFilling
public import OAI.Yamabe.Localization.EnergyHypotheses
public import OAI.Yamabe.Localization.HolonomyFrame
public import OAI.Yamabe.Localization.HolonomyFrameStrip
public import OAI.Yamabe.Localization.CoreHolonomySpec
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.TorusCap.Slope.SlopeRoots
import OAI.Yamabe.TorusCap.Marking.LabelBasic
import OAI.Yamabe.TorusCap.BoundaryHolonomyLoopIdentities
import OAI.Yamabe.TorusCap.DiskBundle.SpinHolonomy
import OAI.Yamabe.Localization.SeamCurvature
import OAI.Yamabe.Localization.HolonomyConfiguration
import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import OAI.Yamabe.Manifolds.Tube.Domains
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Localization.AnnulusVolume
import OAI.Yamabe.Localization.CoreCurvature

namespace OAI

/-!
# From corridor and trail to holonomy power control
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy.CoreEstimates

/-!
## From tap holonomies to core power control

Use global-frame holonomy on disk bundle. The corridor ends at a tap (slice).
To read tap holonomies in the periodic frame a twist occurs on the
first short loop. Homotopic loops at the core translate to powers.
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole

abbrev CapHolonomy := (ℝ → DiskBundle) → GaugeGroup

def corePair (H : CapHolonomy) : GaugeGroup × GaugeGroup :=
  (H (DiskBundle.core ∘ CoreTorus.loopA), H (DiskBundle.core ∘ CoreTorus.loopB))

def CorePowerBounds (p : Slope) (x : GaugeGroup × GaugeGroup) (δ : ℝ) : Prop :=
  dist (x.1 ^ p.nat) GaugeGroup.z ≤ δ ∧ dist x.2 1 ≤ δ

theorem CorePowerBounds.mono {p : Slope} {x : GaugeGroup × GaugeGroup} {δ η : ℝ}
    (h : CorePowerBounds p x δ) (hle : δ ≤ η) :
    CorePowerBounds p x η :=
  ⟨h.1.trans hle, h.2.trans hle⟩

def NearbySliceHolonomy (p : Slope) (r : ℝ) (H : CapHolonomy) (η : ℝ) : Prop :=
  ∃ o : Tor3,
    dist (H (slice p r ∘ yLoop (Pi.single 1 1) o)) GaugeGroup.z ≤ η ∧
    dist (H (slice p r ∘ yLoop (Pi.single 2 1) o)) 1 ≤ η

variable {p : Slope} {r : ℝ} {H : CapHolonomy} {η : ℝ}

/-- Read periodic-frame holonomies in global frame. -/
theorem NearbySliceHolonomy.of_periodic
    (o : Tor3) (h : (Fin 3 → ℤ) → GaugeGroup)
    (small : ∀ i : Fin 3, i ≠ 0 → dist (h (Pi.single i 1)) 1 ≤ η)
    (change : ∃ k : GaugeGroup, ∀ v, h v =
      GaugeGroup.z ^ (v 1) * (k * H (slice p r ∘ yLoop v o) * k⁻¹)) :
    NearbySliceHolonomy p r H η := by
  obtain ⟨k, hk⟩ := change
  have hz : GaugeGroup.z * (k * GaugeGroup.z * k⁻¹) = 1 := by simp [(GaugeGroup.commute_z k).eq, mul_assoc]
  refine ⟨o, ?_, ?_⟩
  · have h₁ := small 1 (by decide)
    rw [hk, Pi.single_eq_same, zpow_one, ← hz, dist_mul_left, dist_mul_right, dist_mul_left] at h₁
    exact h₁
  · have h₂ := small 2 (by decide)
    rw [hk, Pi.single_eq_of_ne (by decide), zpow_zero, one_mul] at h₂
    rwa [← dist_mul_left k, ← dist_mul_right _ _ k⁻¹, mul_one, mul_inv_cancel]

structure HolonomyBounds (K : ℝ) (θ : Solder DiskBundle E4) (d : DiskBundle → ℝ)
    (H : CapHolonomy) : Prop where
  repeatA (n : ℤ) :
    H (fun t => (DiskBundle.core ∘ CoreTorus.loopA) ((n:ℝ) * t)) = (corePair H).1 ^ n
  strip (γ : ℝ × ℝ → DiskBundle) (c : GaugeGroup) (M : ℝ) :
    SmoothOn ⊤ γ square → (∀ s, γ (s, 1) = γ (s, 0)) → (∀ g, Commute c g) →
    (∀ x ∈ square, d (γ x) * ‖θ (γ x) (diffWithin γ square x (1, 0))‖ *
      ‖θ (γ x) (diffWithin γ square x (0, 1))‖ ≤ M) →
    |dist (H (fun t => γ (1, t))) c - dist (H (fun t => γ (0, t))) c| ≤ K * M

variable {K : ℝ} {θ : Solder DiskBundle E4} {d : DiskBundle → ℝ}

theorem HolonomyBounds.power (hc : HolonomyBounds K θ d H)
    (hK : 0 < K) (htap : NearbySliceHolonomy p r H (η/2))
    (hs : BoundedHomotopies p r θ d (η/2/K)) :
    CorePowerBounds p (corePair H) η := by
  obtain ⟨o, h1, h2⟩ := htap
  have sweep (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
      (ha0 : (a : UnitAddCircle) = 0) (hb0 : (b : UnitAddCircle) = 0)
      (c : GaugeGroup) (hcen : ∀ g, Commute c g)
      (near : dist (H (slice p r ∘ short o a b)) c ≤ η/2) :
      dist (H (target p a b)) c ≤ η := by
    obtain ⟨γ, hγ, start, finish, loop, cost⟩ := hs o ha hb ha0 hb0
    have strip := (abs_le.mp (hc.strip γ c _ hγ loop hcen cost)).2
    rw [show (fun t => γ (0, t)) = slice p r ∘ short o a b from funext start,
      show (fun t => γ (1, t)) = target p a b from funext finish,
      mul_div_cancel₀ _ hK.ne'] at strip
    linarith
  rw [← short_one] at h1
  rw [← short_two] at h2
  constructor
  · have h := sweep 1 0 (by simp) (by simp) (by simp) (by simp)
      _ (fun g => (GaugeGroup.commute_z g).symm) h1
    rwa [target_one, hc.repeatA, zpow_natCast] at h
  · have h := sweep 0 1 (by simp) (by simp) (by simp) (by simp)
      _ (fun g => Commute.one_left g) h2
    rw [target_two] at h
    exact h

end

/-!
## Universal strip control constant
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole

variable {Z E : Type} [TopologicalSpace Z] [Space Z] [Model Z E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Universal cost-to-holonomy constant. -/
def HolonomyConstant (K : ℝ) : Prop :=
  ∀ {X : MeasuredManifold.{0} E4}
    {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {T : FrameTest X DiskBundle},
    q.RegularBackground B.rotationBundle → B.Regular ⊤ → B.SmoothConfig ⊤ z → T.Regular B → T.dom = univ →
    HolonomyBounds K (T.θ q.solderForm) (curv q B z ∘ T.f) (T.holonomy B z)

theorem lower_xsm {B : Bundle Z SpinGaugeGroup} {z : Configuration Z} (h : B.SmoothConfig ⊤ z) :
    B.SmoothConfig 0 z :=
  fun x => ⟨SmoothWithin.of_le (h x).1 le_top, SmoothWithin.of_le (h x).2 le_top⟩

theorem exists_control : ∃ K > 0, HolonomyConstant K := by
  obtain ⟨K, hK, strip⟩ := FrameTest.strip
  refine ⟨K, hK, ?_⟩
  intro X q B z T hq hB hz hT hu
  constructor
  · intro n
    exact holonomy_repeat uniqueDiffOnLeaves_univ
      (co_of_xSm (lower_xsm (hT.configuration_univ hu hB hz)))
      (DiskBundle.smooth_core.comp CoreTorus.smooth_loopA)
      (fun _ => mem_univ _) periodicA n
  · intro γ c M hγ loop hcen cost
    simpa using strip hB hz hq hT zero_le_one hγ
      (by rw [hu]; exact mapsTo_univ _ _)
      (fun r _ => loop r) hcen (continuousOn_const (c := M)) cost

end

/-!
## Tap conversion

A corridor estimate concerns the two short periods on its terminal seam in
the periodic (untwisted) frame. Convert to global-frame holonomies in disk bundle
via a belt reference.
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

open Monopole

variable {X : MeasuredManifold.{0} E4}

/-- Enough to find a tap basepoint: small holonomy in the frame untwisted
from disk bundle. -/
def Samples (p : Slope) (r : ℝ)
    (θ : Solder X E4) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (T : FrameTest X DiskBundle) (η : ℝ) : Prop :=
  ∀ S : FrameTest X Tor3, S.Regular B → S.dom = univ → S.f = T.f ∘ slice p r →
    (∀ y v, (T.θ θ).pull (slice p r) y v =
      SO4.val (DiskBundle.shift p (y 1)) (S.θ θ y v)) →
    ∃ o : Tor3, ∀ i : Fin 3, i ≠ 0 →
      dist (S.holonomy B z (yLoop (Pi.single i 1) o)) 1 ≤ η

theorem Samples.nearbySliceHolonomy {p : Slope} {r η : ℝ}
    (hsl : Smooth ⊤ (slice p r))
    {θ : Solder X E4} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {T : FrameTest X DiskBundle}
    (hB : B.Regular ⊤) (hz : B.SmoothConfig ⊤ z) (hT : T.Regular B) (hu : T.dom = univ)
    (hs : Samples p r θ B z T η) :
    NearbySliceHolonomy p r (T.holonomy B z) η := by
  obtain ⟨t, ht⟩ := p.labels_nonempty
  have hroot : DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z := Slope.root_labels ht
  let k : Tor3 → SpinGaugeGroup := fun y => (DiskBundle.collar p t (y 1))⁻¹
  have hk : Smooth ⊤ k := SmoothGroup.smooth_inv.comp ((DiskBundle.smooth_collar hroot).comp (smooth_apply _))
  have hm : ∀ y, slice p r y ∈ T.dom := by rw [hu]; exact fun _ => trivial
  let S := T.pull (slice p r)
  have hS : S.Regular B := hT.pull hsl hm
  let U := S.reframe k
  have hrot (y : Tor3) (v) : (T.θ θ).pull (slice p r) y v =
      SO4.val (DiskBundle.shift p (y 1)) (U.θ θ y v) := by
    have hr : SpinGaugeGroup.rot (k y) = (DiskBundle.shift p (y 1))⁻¹ := by
      rw [show k y = _ from rfl, map_inv, DiskBundle.rot_collar]
    rw [← hT.θ_pull hsl hm]
    unfold U
    rw [FrameTest.θ_reframe, hr, SO4.gl_apply, map_inv]
    simp [S]

  obtain ⟨o, ho⟩ := hs U (hS.reframe hk.smoothOn) rfl rfl hrot
  apply NearbySliceHolonomy.of_periodic o (fun v => U.holonomy B z (yLoop v o)) ho
  obtain ⟨g, hg⟩ := DiskBundle.holonomy_collar hroot (lower_xsm (hS.configuration_univ rfl hB hz)) o
  refine ⟨g, fun v => ?_⟩
  rw [← hT.holonomy_pull hsl hm (smooth_yLoop v o).smoothOn]
  change holonomy ((S.reframe k).configuration B z).A _ = _
  rw [hS.configuration_reframe_univ rfl hk hB]
  exact hg v

end

/-!
## Core control

Combines corridor transport with tap conversion and strip cost.
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole TorusCap.Marking

def CoreHolonomyTransfer (L η δ R : ℝ) : Prop :=
  ∀ {X : MeasuredManifold.{0} E4} [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
    {o : Orientation X} {b : HybridGeometry X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    {A C t ε : ℝ} {j : DiskBundle → X} {r : DiskBundle → SO4} {v : DiskBundle → SpinGaugeGroup}
    {p : Slope} {θ : Solder DiskBundle E4},
    Energy.EstimateHypotheses b o q B z A C t → Energy.EnergyBounds b q B z L ε → ε ≤ Real.exp (-R) →
    Smooth ⊤ j → Clutching.MarkedFillings.IsMark j r B v → Solder.rotate r (q.solderForm.pull j) = θ →
    CoreConnection p o b R j θ (curv q B z ∘ j) δ →
    let pair := Label.holonomyPair (restriction j B v z)
    CorePowerBounds p pair η ∧ pair ∈ Label.window p

theorem bridge (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ R in atTop, CoreHolonomyTransfer L η δ R := by
  obtain ⟨K, hK, hC⟩ := exists_control
  obtain ⟨w, hw, window⟩ := Label.window_buffer
  let e := min η w
  have he : 0 < e := lt_min hη hw
  refine ⟨e/2/K, by positivity, ?_⟩
  filter_upwards [TorusAnnulus.small L (half_pos he)] with R small
  intro X _ _ _ o b q B z A C t ε j r v p θ ready faint hε hj mark hθ trail
  let T : FrameTest X DiskBundle := ⟨univ, j, v⟩
  have hT : T.Regular B := ⟨uniqueDiffOnLeaves_univ, hj.smoothOn, fun y _ => mark.sm y⟩
  have hTθ : T.θ q.solderForm = θ := by
    rw [← hθ]
    have hr : r = fun y => SpinGaugeGroup.rot (v y) := (funext mark.rot).symm
    rw [hr]
    rfl
  rw [← hTθ] at trail
  obtain ⟨u, c, hc, hatt, cheap⟩ := trail
  have hs : Samples p u q.solderForm B z T (e/2) := by
    intro S hS hu hf hframe
    refine small ready faint hε hc hS hu ?_ ?_
    · rw [hf]; exact hatt.points
    · intro y v
      apply (SO4.val (DiskBundle.shift p (y 1))).injective
      rw [← hframe, hatt.shift]
  have hpow : CorePowerBounds p (Label.holonomyPair (restriction j B v z)) e :=
    (hC ready.associatedEquation.good ready.bundle ready.config hT rfl).power hK
      (hs.nearbySliceHolonomy (smooth_slice (tube_identities.so_ann p) hatt.radius)
        ready.bundle ready.config hT rfl) cheap
  have hbuf := hpow.mono (min_le_right _ _)
  exact ⟨hpow.mono (min_le_left _ _), window p _ hbuf.1 hbuf.2⟩

end

/-!
Pull a smooth solder to Euclidean source; no injectivity assumed.
-/
section

open Manifolds
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem solder_flatSource {θ : Solder X V} (h : θ.Regular 1 ⊤)
    {f : F → X} {s : Set F} (hf : SmoothOn ⊤ f s) (hs : UniqueDiffOnLeaves s) :
    SmoothOn ⊤ (θ.pullWithin f s) s := by
  have pull : (((tangentBundle X).pull f).hom 1).SmoothSectionOn ⊤ (θ ∘ f) s :=
    fun x hx => (h _).1.pull (hf x hx) (Set.mapsTo_univ _ _)
  have g := pull.clm_comp (hf.smoothSectionOn_diffWithin le_top hs)
  rw [tangentBundle_self] at g
  exact g

end

/-!
The endpoint estimate.
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole TorusCap.Marking

private lemma continuousOn_cover (p : Slope) :
    ContinuousOn (Solder.pullWithin (endCover p) endDom (DiskBundle.coframe p)) endDom :=
  (solder_flatSource (coframe_identities.goodVB p)
    (so_endCover p (tube_identities.so_ann p)) ud_endDom).continuousOn

private lemma attaches {s : CountTransfer} (hs : s.Compatible) (p : Slope)
    {c : TorusAnnulus (s.filling p)} (hc : c.Matches (s.glue p).tube) :
    Attached p 1 c (s.glue p).right (DiskBundle.coframe p) := by
  refine attached_end hc (tube_identities.good p).smoothOn ?_ ?_
  · intro y v
    rw [coframe_identities.pull_tube ((DiskBundle.tube p).centralSlice_domain y)]
    rfl
  · intro y
    rw [← hs.right_collar p]
    exact (s.glue p).right_mid y

private lemma capFrame {s : CountTransfer} (hs : s.Compatible) (p : Slope) :
    Solder.rotate (s.capGauge p) ((s.equation p).solderForm.pull (s.glue p).right) = DiskBundle.coframe p :=
  congrArg Equation.solderForm (hs.equation_on_cap p)

theorem eventually_endpointHolonomyBounds (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ R in atTop, EndpointHolonomyBounds L η δ R := by
  obtain ⟨cost, hcost, e⟩ := bridge L hη

  obtain ⟨curvature, hcurvature, cheap⟩ := end_threshold
    (fun p => so_endCover p (tube_identities.so_ann p)) continuousOn_cover hcost
  obtain ⟨δ, hδ, small⟩ := Seam.exists_cap_small L hcurvature
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [e] with R step
  intro s p b B v z A C t ε hs mark ready faint hε he dim
  obtain ⟨c, hc, hm⟩ := he
  obtain ⟨⟨power, one⟩, window⟩ := step ready faint hε
    (hs.glue p).smooth_right mark.isMark (capFrame hs p)
    ⟨1, c, hc, attaches hs p hm,
      cheap p _ (fun _ => curv_nonneg ..)
        (small s p B v z hs mark ready.config ready.op dim)⟩
  exact ⟨power, one, window⟩

end

end Yamabe.Localization.Holonomy.CoreEstimates

end
end OAI

namespace OAI

/-! Core holonomy bounds from the estimates in the rescaled chart. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Holonomy.CoreEstimates

open Filter
open scoped Yamabe.NormedInstances

public theorem eventually_coreHolonomyBounds {coreModel : CoreModel} (g : coreModel.Regular)
    {A : ℝ} (_ : 1 ≤ A) (T L : ℝ) :
    ∀ᶠ R in atTop, CoreHolonomyBounds coreModel A T L R := by
  obtain ⟨δ,hδ,h⟩ := bridge L one_pos
  filter_upwards [h,micro_budget g A T L hδ] with R step hb
  intro X _ _ _ o b j r q B v z C t ε hot hj inj mark e d hε ht hc
  exact (step e d hε hj mark rfl (old_trail g hb hj inj mark.sm e d hε ht hc)).2

end Yamabe.Localization.Holonomy.CoreEstimates

end OAI

namespace OAI

/-!
# Core window via corridor and pocket

In both applications the corridor carries short holonomies to an outer
torus of the core region. Straight strips carry these to powers of core
holonomies. At the endpoints this region has fixed geometry; along the
path we first apply small energy regularity in physical pocket charts.
-/

set_option autoImplicit false

public noncomputable section

namespace Yamabe.Localization.Holonomy

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

theorem eventually_endpointHolonomyBounds (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ R in atTop, EndpointHolonomyBounds L η δ R :=
  CoreEstimates.eventually_endpointHolonomyBounds L hη

theorem eventually_coreHolonomyBounds {coreModel : CoreModel} (hCoreModel : coreModel.Regular)
    {A : ℝ} (hA : 1 ≤ A) (T L : ℝ) :
    ∀ᶠ R in atTop, CoreHolonomyBounds coreModel A T L R :=
  CoreEstimates.eventually_coreHolonomyBounds hCoreModel hA T L

end Yamabe.Localization.Holonomy

end

end OAI
