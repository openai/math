module

public import OAI.Yamabe.Localization.CurvatureProfiles
public import OAI.Yamabe.Localization.CoreLoopHomotopy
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

/-!
Bounds on the coordinate holonomies of the core torus. Curvature controls the change in
transport along a homotopy from the diagonal loop to the concatenated coordinate loops.
Transport along the concatenation is a product of powers. A bound on the second holonomy
then gives control of the first power.
-/

namespace OAI

set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy.CoreEstimates

/-!
## Core powers from slice holonomies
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
  dist (x.1 ^ p.multiplicity) GaugeGroup.z ≤ δ ∧ dist x.2 1 ≤ δ

theorem CorePowerBounds.mono {p : Slope} {x : GaugeGroup × GaugeGroup} {δ η : ℝ}
    (h : CorePowerBounds p x δ) (hle : δ ≤ η) :
    CorePowerBounds p x η :=
  ⟨h.1.trans hle, h.2.trans hle⟩

def NearbySliceHolonomy (p : Slope) (r : ℝ) (H : CapHolonomy) (η : ℝ) : Prop :=
  ∃ o : Tor3,
    dist (H (slice p r ∘ yLoop (Pi.single 1 1) o)) GaugeGroup.z ≤ η ∧
    dist (H (slice p r ∘ yLoop (Pi.single 2 1) o)) 1 ≤ η

variable {p : Slope} {r : ℝ} {H : CapHolonomy} {η : ℝ}

/-- Express periodic-frame holonomies in the global frame. -/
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
  concatenated_loop (p : Slope) : H (concatenatedCoreLoop p) = (corePair H).2 ^ p.index * (corePair H).1 ^ p.multiplicity
  strip (γ : ℝ × ℝ → DiskBundle) (c : GaugeGroup) (M : ℝ) :
    SmoothOn ⊤ γ square → (∀ s, γ (s, 1) = γ (s, 0)) → (∀ g, Commute c g) →
    StripCostBound γ θ d M →
    |dist (H (fun t => γ (1, t))) c - dist (H (fun t => γ (0, t))) c| ≤ K * M

variable {K : ℝ} {θ : Solder DiskBundle E4} {d : DiskBundle → ℝ}

private lemma dist_le_dist_pow_mul_add {a b : GaugeGroup} (hb : dist b 1 ≤ η) (n : ℕ) :
    dist a GaugeGroup.z ≤ dist (b ^ n * a) GaugeGroup.z + n * η := by
  induction n with
  | zero => simp
  | succ n ih =>
    let c := b ^ n * a
    have h : dist c (b * c) ≤ η := by
      simpa using (dist_mul_right 1 b c).trans_le ((dist_comm 1 b).trans_le hb)
    have tri := dist_triangle c (b * c) GaugeGroup.z
    rw [pow_succ', mul_assoc, Nat.cast_succ]
    dsimp only [c] at h tri
    linarith

theorem HolonomyBounds.power (hc : HolonomyBounds K θ d H)
    (hK : 0 < K) (hη : 0 < η) (htap : NearbySliceHolonomy p r H η)
    (hs : BoundedHomotopies p r θ d (η / K)) (hbend : CoreHomotopyBound p θ d (η / K)) :
    CorePowerBounds p (corePair H) ((2 * p.index + 3) * η) := by
  obtain ⟨o, h1, h2⟩ := htap
  have sweep (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
      (ha0 : (a : UnitAddCircle) = 0) (hb0 : (b : UnitAddCircle) = 0)
      (c : GaugeGroup) (hcen : ∀ g, Commute c g)
      (near : dist (H (slice p r ∘ short o a b)) c ≤ η) :
      dist (H (target p a b)) c ≤ 2 * η := by
    obtain ⟨γ, hγ, start, finish, loop, cost⟩ := hs o ha hb ha0 hb0
    have strip := (abs_le.mp (hc.strip γ c _ hγ loop hcen cost)).2
    rw [show (fun t => γ (0, t)) = slice p r ∘ short o a b from funext start,
      show (fun t => γ (1, t)) = target p a b from funext finish,
      mul_div_cancel₀ _ hK.ne'] at strip
    linarith
  rw [← short_one] at h1
  rw [← short_two] at h2
  have central := fun g => (GaugeGroup.commute_z g).symm
  have near := sweep 1 0 (by simp) (by simp) (by simp) (by simp) _ central h1
  have second : dist (corePair H).2 1 ≤ 2 * η := by
    simpa only [target_two, corePair] using sweep 0 1 (by simp) (by simp) (by simp) (by simp)
      _ (fun g => Commute.one_left g) h2
  have word : dist (H (concatenatedCoreLoop p)) GaugeGroup.z ≤ 3 * η := by
    by_cases hp : p.index = 0
    · rw [concatenatedCoreLoop, ite_eq_left hp]; linarith
    rw [concatenatedCoreLoop, ite_eq_right hp]
    have strip := (abs_le.mp (hc.strip _ _ _ (smooth_coreLoopHomotopy p).smoothOn
      (coreLoopHomotopy_closed p) central (hbend hp))).2
    rw [coreLoopHomotopy_zero, mul_div_cancel₀ _ hK.ne'] at strip
    linarith
  rw [hc.concatenated_loop] at word
  exact ⟨(dist_le_dist_pow_mul_add second p.index).trans (by linarith), second.trans (by gcongr; linarith)⟩

end

/-!
## A uniform bound for strip transport
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole

variable {Z E : Type} [TopologicalSpace Z] [Space Z] [Model Z E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform bound on the change in holonomy per unit of curvature cost. -/
def HolonomyConstant (K : ℝ) : Prop :=
  ∀ {X : MeasuredManifold.{0} E4}
    {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {T : FrameTest X DiskBundle},
    q.RegularBackground B.rotationBundle → B.Regular ⊤ → B.SmoothConfig ⊤ z → T.Regular B → T.dom = univ →
    HolonomyBounds K (T.θ q.solderForm) (curv q B z ∘ T.f) (T.holonomy B z)

theorem smoothConfig_zero_of_top {B : Bundle Z SpinGaugeGroup} {z : Configuration Z} (h : B.SmoothConfig ⊤ z) :
    B.SmoothConfig 0 z :=
  fun x => ⟨SmoothWithin.of_le (h x).1 le_top, SmoothWithin.of_le (h x).2 le_top⟩

theorem exists_holonomyConstant : ∃ K > 0, HolonomyConstant K := by
  obtain ⟨K, hK, strip⟩ := FrameTest.strip
  refine ⟨K, hK, ?_⟩
  intro X q B z T hq hB hz hT hu
  constructor
  · exact holonomy_concatenatedCoreLoop (co_of_xSm (smoothConfig_zero_of_top (hT.configuration_univ hu hB hz)))
  · intro γ c M hγ loop hcen cost
    simpa using strip hB hz hq hT zero_le_one hγ
      (by rw [hu]; exact mapsTo_univ _ _)
      (fun r _ => loop r) hcen (continuousOn_const (c := M)) cost

end

/-!
## Conversion to a periodic frame
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

open Monopole

variable {X : MeasuredManifold.{0} E4}

/-- A basepoint on a torus slice with small holonomy in the periodic frame. -/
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
  -- The collar gauge gives a periodic lift of the frame change to SpinGaugeGroup.
  -- Its central factor contributes the power of GaugeGroup.z to the holonomy.
  have hroot : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z := Slope.root_labels ht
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
  obtain ⟨g, hg⟩ := DiskBundle.holonomy_collar hroot (smoothConfig_zero_of_top (hS.configuration_univ rfl hB hz)) o
  refine ⟨g, fun v => ?_⟩
  rw [← hT.holonomy_pull hsl hm (smooth_yLoop v o).smoothOn]
  change holonomy ((S.reframe k).configuration B z).A _ = _
  rw [hS.configuration_reframe_univ rfl hk hB]
  exact hg v

end

/-!
## Control along a path to the core
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole TorusCap.Marking

def CoreHolonomyTransfer (p : Slope) (L η δ R : ℝ) : Prop :=
  ∀ {X : MeasuredManifold.{0} E4} [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
    {o : Orientation X} {b : HybridGeometry X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    {A C t ε : ℝ} {j : DiskBundle → X} {r : DiskBundle → SO4} {v : DiskBundle → SpinGaugeGroup}
    {θ : Solder DiskBundle E4},
    Energy.EstimateHypotheses b o q B z A C t → Energy.EnergyBounds b q B z L ε → ε ≤ Real.exp (-R) →
    Smooth ⊤ j → Clutching.MarkedFillings.IsMark j r B v → Solder.rotate r (q.solderForm.pull j) = θ →
    CoreHomotopyBound p θ (curv q B z ∘ j) δ →
    CoreConnection p o b R j θ (curv q B z ∘ j) δ →
    let pair := Label.holonomyPair (restriction j B v z)
    CorePowerBounds p pair η ∧ pair ∈ Label.window p

theorem exists_coreHolonomyTransfer (p : Slope) (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ R in atTop, CoreHolonomyTransfer p L η δ R := by
  obtain ⟨K, hK, hC⟩ := exists_holonomyConstant
  obtain ⟨w, hw, window⟩ := Label.window_buffer p
  let e := min η w
  have he : 0 < e := lt_min hη hw
  let a : ℝ := 2 * p.index + 3
  have ha : 0 < a := by unfold a; positivity
  refine ⟨e / a / K, by positivity, ?_⟩
  filter_upwards [TorusAnnulus.small L (div_pos he ha)] with R small
  intro X _ _ _ o b q B z A C t ε j r v θ ready faint hε hj mark hθ bend trail
  let T : FrameTest X DiskBundle := ⟨univ, j, v⟩
  have hT : T.Regular B := ⟨uniqueDiffOnLeaves_univ, hj.smoothOn, fun y _ => mark.sm y⟩
  have hTθ : T.θ q.solderForm = θ := by
    rw [← hθ]
    have hr : r = fun y => SpinGaugeGroup.rot (v y) := (funext mark.rot).symm
    rw [hr]
    rfl
  rw [← hTθ] at trail bend
  obtain ⟨u, c, hc, hatt, cheap⟩ := trail
  have hs : Samples p u q.solderForm B z T (e / a) := by
    intro S hS hu hf hframe
    refine small ready faint hε hc hS hu ?_ ?_
    · rw [hf]; exact hatt.points
    · intro y v
      apply (SO4.val (DiskBundle.shift p (y 1))).injective
      rw [← hframe, hatt.shift]
  have hpow : CorePowerBounds p (Label.holonomyPair (restriction j B v z)) e := by
    rw [← mul_div_cancel₀ e ha.ne']
    exact (hC ready.associatedEquation.good ready.bundle ready.config hT rfl).power hK (div_pos he ha)
      (hs.nearbySliceHolonomy (smooth_slice (tube_identities.so_ann p) hatt.radius)
        ready.bundle ready.config hT rfl) cheap bend
  have hbuf := hpow.mono (min_le_right _ _)
  exact ⟨hpow.mono (min_le_left _ _), window _ hbuf.1 hbuf.2⟩

end

/-!
## Pullback of the coframe to a subset of a normed space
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
## The two endpoint estimates
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole TorusCap.Marking

private lemma exists_sweep_and_homotopy_threshold (p : Slope) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ > 0, ∀ d : DiskBundle → ℝ, (∀ x, 0 ≤ d x) → (∀ x, d x ≤ σ) →
      BoundedHomotopies p 1 (DiskBundle.coframe p) d δ ∧ CoreHomotopyBound p (DiskBundle.coframe p) d δ := by
  have good := coframe_identities.goodVB (n := ⊤) p
  have smooth := so_endCover p (tube_identities.so_ann p)
  obtain ⟨u, hu, h⟩ := end_threshold p smooth
    (solder_flatSource good smooth ud_endDom).continuousOn hδ
  obtain ⟨v, hv, h'⟩ := exists_coreHomotopy_threshold p _
    (solder_flatSource good (smooth_coreLoopHomotopy p).smoothOn (uniqueDiffOnLeaves_selfModel.mpr ud_square)).continuousOn hδ
  exact ⟨min u v, lt_min hu hv, fun d hd hs =>
    ⟨h d hd fun x => (hs x).trans (min_le_left ..),
     h' d fun x => (hs x).trans (min_le_right ..)⟩⟩

private lemma attaches {s : CountTransfer} (hs : s.Compatible) (p : FillingSide)
    {c : TorusAnnulus (s.filling p)} (hc : c.Matches (s.glue p).tube) :
    Attached (s.slope p) 1 c (s.glue p).right (DiskBundle.coframe (s.slope p)) := by
  refine attached_end hc (tube_identities.good (s.slope p)).smoothOn ?_ ?_
  · intro y v
    rw [coframe_identities.pull_tube ((DiskBundle.tube (s.slope p)).centralSlice_domain y)]
    rfl
  · intro y
    rw [← hs.right_collar p]
    exact (s.glue p).right_mid y

private lemma capFrame {s : CountTransfer} (hs : s.Compatible) (p : FillingSide) :
    Solder.rotate (s.capGauge p) ((s.equation p).solderForm.pull (s.glue p).right) = DiskBundle.coframe (s.slope p) :=
  congrArg Equation.solderForm (hs.equation_on_cap p)

theorem _root_.OAI.Yamabe.Localization.Holonomy.eventually_endpointHolonomyBounds (j : ℕ) (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ R in atTop, EndpointHolonomyBounds j L η δ R := by
  choose cost hcost reach using fun p => exists_coreHolonomyTransfer (FillingSide.slope j p) L hη
  choose σ hσ cheap using fun p => exists_sweep_and_homotopy_threshold (FillingSide.slope j p) (hcost p)
  obtain ⟨δ, hδ, small⟩ := Seam.exists_cap_small j L (lt_min (hσ .old) (hσ .new))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_all.mpr reach] with R step
  intro s p b B v z A C t ε hj hs mark ready faint hε he dim
  subst j
  obtain ⟨c, hc, hm⟩ := he
  have bound := small s p B v z rfl hs mark ready.config ready.op dim
  have hmin : min (σ .old) (σ .new) ≤ σ p := by cases p <;> simp
  obtain ⟨straight, bend⟩ := cheap p (curv (s.equation p) B z ∘ (s.glue p).right)
    (fun _ => curv_nonneg ..) (fun w => (bound w).trans hmin)
  obtain ⟨⟨power, one⟩, window⟩ := step p ready faint hε
    (hs.glue p).smooth_right mark.isMark (capFrame hs p)
    bend ⟨1, c, hc, attaches hs p hm, straight⟩
  exact ⟨power, one, window⟩

end

end Yamabe.Localization.Holonomy.CoreEstimates

end

end OAI

namespace OAI

/-!
## Estimates along the original filling
-/

set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Holonomy.CoreEstimates

open Filter
open scoped Yamabe.NormedInstances

public theorem _root_.OAI.Yamabe.Localization.Holonomy.eventually_coreHolonomyBounds
    {coreModel : CoreModel} (g : coreModel.Regular)
    {A : ℝ} (_ : 1 ≤ A) (T L : ℝ) :
    ∀ᶠ R in atTop, CoreHolonomyBounds coreModel A T L R := by
  obtain ⟨δ, hδ, h⟩ := exists_coreHolonomyTransfer .old L one_pos
  filter_upwards [h, micro_budget g A T L hδ] with R step hb
  intro X _ _ _ o b j r q B v z C t ε hot hj inj mark e d hε ht hc
  exact (step e d hε hj mark rfl (fun h => (h rfl).elim)
    (old_trail g hb hj inj mark.sm e d hε ht hc)).2

end Yamabe.Localization.Holonomy.CoreEstimates

end OAI
