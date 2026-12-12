module

public import OAI.Yamabe.Localization.SideLimit
public import OAI.Yamabe.Localization.FrontierAvoidance
import OAI.Yamabe.TorusCap.DiskBundle.SpinClassify
import OAI.Yamabe.TorusCap.DiskBundle.SpinCompatibility
import OAI.Yamabe.TorusCap.DiskBundle.SpinSolution
import OAI.Yamabe.TorusCap.BoundaryHolonomySeam
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.SobolevConvergence
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
import OAI.Yamabe.TorusCap.Slope.SlopeRoots
import OAI.Yamabe.Gauge.GaugeEvaluation
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.FiniteProducts
public import OAI.Yamabe.Localization.EnergyConvergence
public import OAI.Yamabe.TorusCap.BoundaryHolonomyData
public import OAI.Yamabe.TorusCap.BoundaryFieldTrace
import OAI.Yamabe.Localization.HolonomyConfiguration
import OAI.Yamabe.TorusCap.BoundaryHolonomyLoopIdentities
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.Continuity
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Manifolds.Bundle.Tensors
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Manifolds.Boundary
import OAI.Yamabe.Localization.EnergyControl
import OAI.Yamabe.Localization.TraceRigidity
import OAI.Yamabe.Localization.CollarGluingCompact
import OAI.Yamabe.Localization.BoundaryCompactness
import OAI.Yamabe.TorusCap.Slope.SlopeFacts
import OAI.Yamabe.Localization.CylinderTraceLimit
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities

/-!
Passing seam traces and sampled holonomies to the limit gives uniform improvement of the
gauge bounds for a fixed pair of domains.
-/

namespace OAI

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 4096

@[expose] public noncomputable section

namespace Yamabe.Localization.Seam.Frontier

open Filter Topology Set Manifolds Monopole TorusCap Gauge TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open scoped Yamabe.NormedInstances

local notation "overlap" => (1 : Bundle DiskBundle SpinGaugeGroup)
local notation "CField" => ConfigurationSpace overlap (gaugeOrder + 1)

/-- Proximity to the reference cap configuration up to a gauge fixing the seam. -/
def Approaches (p : Slope) (φ : TorusAngles) (ε : ℝ) (w : CField) : Prop :=
  ∃ g : SobolevGaugeGroup overlap (gaugeOrder + 2),
    (∀ y, g ((DiskBundle.tube p).centralSlice y) = 1) ∧
      dist ((configurationAction overlap (gaugeOrder + 1)).act g w) (Cigar.capField φ) < ε

private lemma into_GG {g : DiskBundle → SpinGaugeGroup} (hg : (overlap).Gauge overlap ⊤ g) :
    ∃ v : SobolevGaugeGroup overlap (gaugeOrder + 2), v.val = g := by
  exact ⟨SobolevGaugeGroup.ofSmooth overlap _ g hg, SobolevGaugeGroup.val_ofSmooth _ _ _ _⟩

variable {p : Slope} {φ : TorusAngles} {I : Type} {l : Filter I} [l.NeBot]
  {z : I → CField}

omit [l.NeBot] in
/-- If we can identify the patch limit with reference, compose gauges
and convert smooth convergence to Sobolev proximity. -/
private theorem approaches_of_arrive {u : I → DiskBundle → SpinGaugeGroup}
    {z₀ : Configuration DiskBundle}
    (arr : Patch.SmoothGaugeLimit l (DiskBundle.equation p) overlap (fun i => configuration (z i)) u z₀ univ)
    (dir : ∀ᶠ i in l, ∀ y, u i ((DiskBundle.tube p).centralSlice y) = 1)
    {g : DiskBundle → SpinGaugeGroup} (hg : (overlap).Gauge overlap ⊤ g)
    (hgdir : ∀ y, g ((DiskBundle.tube p).centralSlice y) = 1)
    (heq : (overlap).act overlap g z₀ = DiskBundle.referenceConfiguration φ)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, Approaches p φ ε (z i) := by
  let r i := (overlap).act overlap g ((overlap).act overlap (u i) (configuration (z i)))
  have lim : (overlap).ConfigConverges l ⊤ r (DiskBundle.referenceConfiguration φ) := by
    rw [← heq]
    have good : (overlap).Regular ⊤ := Fact.out
    exact arr.conv.act good.regularOn good.regularOn isOpen_univ
      (Bundle.MapConvergesOn.const (hg.smoothBundleMap.of_le le_top).smoothBundleMapOn)
  have lim' : Tendsto (fun i => toConfigurationSpace overlap (gaugeOrder + 1) (r i)) l (𝓝 (Cigar.capField φ)) :=
    lim.tendsto_toXC _
  obtain ⟨k, hk⟩ := into_GG hg

  filter_upwards [arr.gauge, dir, lim'.eventually (Metric.ball_mem_nhds _ he)] with i hi hd hdist
  obtain ⟨j, hj⟩ := into_GG (g := u i) (by simpa using hi)
  refine ⟨k * j, ?_, ?_⟩
  · intro y
    simp [hk, hj, hd, hgdir]
  · have hr : r i = configuration ((configurationAction overlap (gaugeOrder + 1)).act (k * j) (z i)) := by
      rw [AffineAction.mul_act, config_configurationAction_act, config_configurationAction_act, hk, hj]
    rw [hr, toConfigurationSpace_cfg] at hdist
    exact hdist

lemma collarCompatible_cap (label : φ ∈ p.labels) :
    CollarCompatible (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) (DiskBundle.equation p) :=
  DiskBundle.collar_compatible (Slope.root_labels label)

lemma wide_cap (p : Slope) : 1 / 8 < (DiskBundle.tube p).width := by
  rw [DiskBundle.tube_width]
  norm_num

theorem facts_cap (label : φ ∈ p.labels)
    {L ρ : ℝ} {δ : I → ℝ} (dlim : Tendsto δ l (𝓝 0)) {r : I → TangentialTrace}
    (smooth : ∀ᶠ i in l, (overlap).SmoothConfig ⊤ (configuration (z i)))
    (dim : ∀ᶠ i in l, SmallEnergyOn (DiskBundle.equation p) overlap (configuration (z i)) L (δ i) univ)
    (hs : ∀ᶠ i in l, tubeSize (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) φ (configuration (z i)) ≤ ρ)
    (ht : ∀ᶠ i in l, ⇑(r i) = configurationPointwiseTrace (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) (configuration (z i)))
    (compact : Patch.DirichletCompactOn l (DiskBundle.equation p) overlap (fun i => configuration (z i))) :
    ∃ r₀ : TangentialTrace,
      TraceLimitProperties l r r₀ φ ρ (fun i => tubeSize (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) φ (configuration (z i))) ∧
      MeridionalHolonomy p.multiplicity p.index r₀ ∧
      (r₀ = referenceTrace φ → ∀ ε > 0, ∀ᶠ i in l, Approaches p φ ε (z i)) := by
  have root := Slope.root_labels label
  have ready := collarCompatible_cap label
  have side : (DiskBundle.tube p).side ≠ .both := by simp [DiskBundle.tube_side]
  obtain ⟨u, z₀, arr, dir⟩ := compact.whole
  obtain ⟨hv, hf, r₀, hr, facts⟩ := facts_arrive ready (wide_cap p) side dlim smooth dim
    tendsto_const_nhds hs ht isOpen_univ (subset_univ _) arr dir

  have sm : (overlap).SmoothConfig ⊤ z₀ := fun x => arr.smooth _ (mem_univ x)
  have v0 : z₀.v = 0 := funext (fun x => hv x (mem_univ x))
  have f0 : (overlap).adjointGaugeBundle.curvature z₀.A = 0 := funext (fun x => hf x (mem_univ x))
  refine ⟨r₀, facts, ?_, ?_⟩
  · rw [hr, MeridionalHolonomy, sliceHolonomy, sliceConnection_seam ready.tube ready.bundle]
    exact DiskBundle.meridionalHolonomy sm f0 root
  · intro heq
    have he : configurationPointwiseTrace (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) z₀ =
        configurationPointwiseTrace (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) (DiskBundle.referenceConfiguration φ) := by
      rw [← hr, heq]
      rw [DiskBundle.trX0_referenceConfiguration root]
      exact funext (referenceTrace_apply _)
    -- Thus seam pullbacks coincide (apply slice_seam both ways,
    -- cancel frame change). Use flat classification relative to that restriction.
    have both := (slice_seam ready.tube ready.bundle z₀).symm
    rw [he, slice_seam ready.tube ready.bundle] at both
    obtain ⟨g, hg, hrot, hdir, hact⟩ := DiskBundle.exists_gauge_rel (p := p) (t := φ) sm f0 v0
      (funext (fun y => Bundle.actWithin_inj.mp (congrFun both y)))
    have gauge : (overlap).Gauge overlap ⊤ g := ⟨(Bundle.smoothFrame_one.mpr hg).smoothBundleMap, hrot⟩
    apply approaches_of_arrive arr _ gauge hdir hact
    exact dir.mono (fun _ => dir_mid ready.tube side (subset_univ _))

end Yamabe.Localization.Seam.Frontier

end

end OAI

namespace OAI

/-!
## Continuity of holonomy in the trace and basepoint
-/

set_option maxSynthPendingDepth 8

public noncomputable section

namespace Yamabe.Localization.Seam.Frontier

open Filter Topology Set MeasureTheory Manifolds Monopole TorusCap
open scoped Yamabe.NormedInstances

private lemma family {X : Type} [TopologicalSpace X] [Space X]
    {A : X → Tor3 → (Fin 3 → ℝ) →L[ℝ] Monopole.GaugeAlgebra}
    (hA : Smooth 0 (Function.uncurry A))
    {γ : X → ℝ → Tor3} (hγ : Smooth 1 (Function.uncurry γ)) :
    Continuous (fun p => Holonomy.holonomy (A p) (γ p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine Holonomy.continuousAt_holonomy_family (A := A) ?_ hγ.smoothOn
  intro x
  rw [Bundle.ConnectionFamilyAt, Bundle.connectionFamilyWithin_one_iff, tangentBundle_flat, Bundle.hom_one_one, Bundle.pull_one, Bundle.smoothSectionWithin_one]
  exact hA.smoothWithin

lemma continuous_sliceHol (v : Fin 3 → ℤ) :
    Continuous (fun p : TangentialTrace × Tor3 => sliceHolonomy p.1 v p.2) := by
  refine family (X := TangentialTrace × Tor3) (A := fun p => sliceConnection p.1)
    (γ := fun p => yLoop v p.2) ?_ ?_
  · let f := fun q : (TangentialTrace × Tor3) × Tor3 => (q.1.1, q.2)
    have hf : Continuous f := (continuous_fst.comp continuous_fst).prodMk continuous_snd
    change Smooth 0 (sliceConnectionLinear ∘ (fun p : TangentialTrace × Tor3 => p.1 p.2) ∘ f)
    rw [smooth_zero_iff_full]
    exact sliceConnectionLinear.continuous.comp (TangentialTrace.continuous_uncurry.comp hf)
  · have e : Function.uncurry (fun p : TangentialTrace × Tor3 => yLoop v p.2) =
        (fun q => q.1.2 + yLoop v 0 q.2) := by
      funext q
      simp only [Function.uncurry, yLoop, zero_add]
    rw [e]
    exact (smooth_snd.comp smooth_fst).add_torus ((smooth_yLoop v 0).comp smooth_snd)

theorem sampled_lim {I : Type} {U : Ultrafilter I} {δ : I → ℝ} {u : I → TangentialTrace}
    {a : TangentialTrace}
    (hδ : Tendsto δ U (𝓝 0)) (hu : Tendsto u U (𝓝 a))
    (h : ∀ᶠ i in U, Sampled (δ i) (u i)) :
    Sampled 0 a := by
  simp only [Sampled] at h
  obtain ⟨o, ho⟩ := h.choice
  obtain ⟨x, _, hx⟩ := pick_limit (U := U) isCompact_univ o (Eventually.of_forall fun _ => trivial)
  refine ⟨x, fun i hi => ?_⟩
  exact le_of_tendsto_of_tendsto
    (((continuous_sliceHol _).continuousAt.tendsto.comp (hu.prodMk_nhds hx)).dist tendsto_const_nhds)
    hδ (ho.mono fun _ h => h i hi)

end Yamabe.Localization.Seam.Frontier

end

end OAI

namespace OAI

/-!
## Uniform bounds on fixed domains
-/

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 4096

@[expose] public noncomputable section

namespace Yamabe.Localization.Seam.Frontier

open Filter Topology Set Manifolds Monopole TorusCap Gauge TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open scoped Yamabe.NormedInstances

local notation "overlap" => (1 : Bundle DiskBundle SpinGaugeGroup)
local notation "CField" => ConfigurationSpace overlap (gaugeOrder + 1)

venues X E

variable (X) in
structure SeamData where
  angles : TorusAngles
  h : ℝ
  u : TangentialTrace
  v : TangentialTrace
  x : Configuration X
  y : CField

section

variable (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) (q : Equation X)
  (K : Set TorusAngles) (p : Slope) (tx : Bool) (φ : TorusAngles) (L ρ : ℝ)

structure Valid (δ : ℝ) (T : SeamData X) : Prop where
  mem : T.angles ∈ K
  smooth : B.bundle.SmoothConfig ⊤ T.x
  solves : q.operator B.bundle T.x = 0
  smallEnergy : SmallEnergyOn q B.bundle T.x L δ univ
  smoothC : (overlap).SmoothConfig ⊤ (configuration T.y)
  solvesC : (DiskBundle.equation p).operator overlap (configuration T.y) = 0
  capEnergyBound : SmallEnergyOn (DiskBundle.equation p) overlap (configuration T.y) L δ univ
  edges : BoundaryConditions tx φ T.angles T.h T.u T.v ρ t B T.x (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) (configuration T.y)
  sampled : Sampled δ T.u

def ImprovedTubeBound (ε : ℝ) (T : SeamData X) : Prop :=
  tubeSize t B T.angles T.x < ε ∧
  tubeSize (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) φ (configuration T.y) < ε ∧
  (tx = true → NearCap p φ ε T.u T.v T.y)

end

variable [HasBoundaryCharts X ⊤]
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
  (ready : CollarCompatible t B q) (side : t.side = .neg)
  (wide : 1 / 8 < t.width) (covers : t.Covers)
  {K : Set TorusAngles} (hK : IsCompact K)
  {p : Slope} {tx : Bool} {φ : TorusAngles} (label : φ ∈ p.labels)
  {L ρ : ℝ}

include ready side wide covers hK label

private theorem better_limit (rigid : RigidityRadius K p tx φ ρ)
    {ε : ℝ} (he : 0 < ε)
    {I : Type} {U : Ultrafilter I} (δ : I → ℝ) (T : I → SeamData X)
    (dlim : Tendsto δ U (𝓝 0))
    (hv : ∀ᶠ i in U, Valid t B q K p tx φ L ρ (δ i) (T i)) :
    ∀ᶠ i in U, ImprovedTubeBound t B p tx φ ε (T i) := by
  obtain ⟨θ, hθ, θlim⟩ := pick_limit hK (fun i => (T i).angles) (hv.mono fun _ h => h.mem)
  obtain ⟨h₀, h01, hlim⟩ := pick_limit isCompact_Icc (fun i => (T i).h)
    (hv.mono fun _ h => h.edges.parameterRange)

  -- Compactness on both fixed domains.
  obtain ⟨compact, compactC⟩ :
      Patch.DirichletCompactOn U q B.bundle (fun i => (T i).x) ∧
      Patch.DirichletCompactOn U (DiskBundle.equation p) overlap (fun i => configuration (T i).y) := by
    apply Patch.compact_pair (L := L) (ρ := ρ) (tx := tx) (φ := φ)
      (θ := fun i => (T i).angles)
      ready side wide covers
      (collarCompatible_cap label) (DiskBundle.tube_side p) (wide_cap p) (tube_identities.covers p)
      hK
    filter_upwards [hv, dlim.eventually (gt_mem_nhds Patch.curvatureThreshold_pos)] with i v d
    have de : δ i ≤ Patch.curvatureThreshold := le_of_lt d
    exact ⟨curvatureControlled_of_smallEnergy de v.smooth v.solves v.smallEnergy,
      curvatureControlled_of_smallEnergy de v.smoothC v.solvesC v.capEnergyBound, v.mem, _, _, _, v.edges⟩

  -- Consequences at limiting traces.
  obtain ⟨u, hu⟩ := facts_side (r := fun i => (T i).u) (ρ := ρ) (L := L)
    ready wide (by simp [side]) dlim
    (hv.mono fun _ h => h.smooth)
    (hv.mono fun _ h => h.smallEnergy)
    θlim
    (hv.mono fun _ h => h.edges.exteriorSize)
    (hv.mono fun _ h => h.edges.exteriorTrace)
    compact
  obtain ⟨v, hv', mer, near⟩ := facts_cap (z := fun i => (T i).y) (r := fun i => (T i).v)
    (ρ := ρ) (L := L) label dlim
    (hv.mono fun _ h => h.smoothC)
    (hv.mono fun _ h => h.capEnergyBound)
    (hv.mono fun _ h => h.edges.capSize)
    (hv.mono fun _ h => h.edges.capTrace)
    compactC

  -- The limit trace has to be exactly the reference on both sides.
  have test : TraceTest tx φ θ h₀ u v :=
    TraceTest.lim θlim hlim hu.lim hv'.lim (hv.mono fun _ h => h.edges.test)
  have sampled : Sampled 0 u := sampled_lim dlim hu.lim (hv.mono fun _ h => h.sampled)
  obtain ⟨eu, ev⟩ := rigid θ hθ h₀ h01 u v test hu.flat hv'.flat hu.small hv'.small sampled mer

  -- This suffices for *all* the improvement conclusions.
  filter_upwards [(hu.clears eu).eventually (gt_mem_nhds he),
      (hv'.clears ev).eventually (gt_mem_nhds he),
      hu.lim.eventually (Metric.ball_mem_nhds _ he),
      hv'.lim.eventually (Metric.ball_mem_nhds _ he),
      near ev ε he]
    with i small smallC traceE traceC cap
  refine ⟨small, smallC, ?_⟩
  intro htx
  have e : θ = φ := (show θ = φ ∧ Transmission φ h₀ u v by
    simpa [TraceTest, htx] using test).1
  rw [eu, e] at traceE
  rw [ev] at traceC
  exact ⟨traceE, traceC, cap⟩

private theorem better_fixed (L : ℝ) (rigid : RigidityRadius K p tx φ ρ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ T,
      Valid t B q K p tx φ L ρ δ T → ImprovedTubeBound t B p tx φ ε T := by
  apply eventually_of_uniform
  intro δ T hδ h
  exact better_limit ready side wide covers hK label rigid he δ T
    (hδ.mono_right nhdsWithin_le_nhds) (.of_forall h)

omit label in
/-- Finish via finiteness of the discrete choices. -/
theorem better {S : Set Slope} (hS : S.Finite) (L : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ε > 0,
    ∃ δ > 0, ∀ p ∈ S, ∀ tx φ, φ ∈ p.labels → ∀ T,
      Valid t B q K p tx φ L ρ δ T → ImprovedTubeBound t B p tx φ ε T := by
  have hr : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ S, ∀ tx φ, φ ∈ p.labels → RigidityRadius K p tx φ ρ :=
    hS.eventually_all.mpr (fun p _ => eventually_all.mpr (fun tx =>
      p.finite_labels.eventually_all.mpr (eventually_rigid K hK p tx)))
  filter_upwards [hr] with ρ rigid
  intro ε he
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ S, ∀ tx φ, φ ∈ p.labels → ∀ T,
      Valid t B q K p tx φ L ρ δ T → ImprovedTubeBound t B p tx φ ε T :=
    hS.eventually_all.mpr (fun p hp => eventually_all.mpr (fun tx =>
      p.finite_labels.eventually_all.mpr (fun φ lab =>
        better_fixed ready side wide covers hK lab L (rigid p hp tx φ lab) he)))
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ > 0 := self_mem_nhdsWithin
  exact (pos.and hd).exists

end Yamabe.Localization.Seam.Frontier

end

end OAI
