module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeCompactData
public import OAI.Yamabe.Localization.CylinderEdges
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeTube
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeFlat
import OAI.Yamabe.TorusCap.Boundary.CompactnessSmoothing
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.TorusCap.Boundary.CollarCut
import OAI.Yamabe.TorusCap.Boundary.GaugeTube
import OAI.Yamabe.Manifolds.Bundle.CollarConvergence
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.EquationLocal
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-!
# Local compactness at the seam

For solutions on the two pieces, temporalize on the cylindrical regions.
The equations and the boundary condition are still satisfied there.
The guard exactly controls derivatives needed to start bootstrap.
Thus the smoothing theorem applies. In gauges fixing the seam we get
convergence right up to it.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge
open Construction

open Manifolds Monopole Collar Set Filter Topology

open Bundle Compactness

venues X E
venues X' E'

section Tube

private def rep (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (z : Configuration X) : Configuration Cyl :=
  temp t.side (cutConfig t B z)

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X} {n : ℕ∞}

section One

variable {z : Configuration X}
variable (hR : CollarCompatible t B q) (hw : 1/8 < t.width)
include hR hw

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]

private theorem regular (hz : B.bundle.SmoothConfig n z) :
    P0.SmoothConfigOn n (cutConfig t B z) (slab t.side) :=
  cut_regular hR.tube hw hR.bundle (fun x _ => hz x)

private theorem trace_rep (hz : B.bundle.SmoothConfig 6 z) (y : Tor3) :
    configurationPointwiseTrace t B z y = (pack (rep t B z (0,y))).tan :=
  (temp_start (regular hR hw hz) y).symm

private theorem op_rep (hz : B.bundle.SmoothConfig 6 z) (hop : q.operator B.bundle z = 0) :
    EqOn (cylinderEquation.operatorWithin P0 (rep t B z) (halfOpen t.side)) 0 (halfOpen t.side) := by
  intro p hp
  have hs := halfOpen_subset_slab hp
  have hd := slab_subset_domain hw hs
  have hz1 := hz.of_le (by decide : (1 : ℕ∞) ≤ 6)
  have hr := regular hR hw hz
  have hg := (gaugeOn_tempGauge hr).of_le (by decide : (2 : ℕ∞) ≤ 6)
  unfold rep
  rw [Equation.operatorWithin_mono hp halfOpen_subset_slab (ud_halfOpen _) (ud_slab _)
      regularWithin_one (((xo_temp hr).of_le (by decide : (1 : ℕ∞) ≤ 5)) p hs),
    temp,
    Equation.operatorWithin_actW hs (ud_slab _)
      (good_cylinderEquation.prescription.eqv p (mem_univ _)) regularWithin_one regularWithin_one (hg.smoothBundleMapOn p hs) rfl
      (eventually_nhdsWithin_of_forall hg.rotationBundle) (regular hR hw hz1 p hs),
    Equation.operatorWithin_mono hs (slab_subset_domain hw) (ud_slab _) t.uniqueDiffOnLeaves_domain regularWithin_one
      (xo_cutConfig hR.tube hR.bundle hz1 p hd),
    hR.operatorWithin_cutConfig_zero hz1 hop hd]
  exact map_zero _

private theorem ok_rep {side : Side} (hs : t.side = side)
    (hz : B.bundle.SmoothConfig 6 z) (hop : q.operator B.bundle z = 0)
    {C : ℝ} {θ : TorusAngles} (hb : tubeSize t B θ z ≤ C) :
    TemporalBounds C side θ (rep t B z) := by
  subst side
  have hr := regular hR hw hz
  exact {
    reg := ((smoothOn_temp hr).mono halfOpen_subset_slab).of_le (by decide)
    normal := fun _ hp => normal_temp hr (halfOpen_subset_slab hp)
    op := op_rep hR hw hz hop
    bounds := fun i _ hk _ hp => (le_size hr θ i hk (halfOpen_subset_slab hp)).trans hb
  }

end

end One

private def castBack (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (z : Configuration X) : X → SpinGaugeGroup :=
  uncutH t B B (tempGauge (cutConfig t B z))

local notation "V" => t.embedding '' halfOpen t.side

variable (hR : CollarCompatible t B q) (hw : 1/8 < t.width) (hn : 6 ≤ n)
include hR hw hn

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
/-- Transfer back the gauge and its effect. -/
private theorem transfer {z : Configuration X} (hz : B.bundle.SmoothConfig n z) :
    B.bundle.GaugeOn B.bundle n (castBack t B z) V ∧
    (∀ y, castBack t B z (t.centralSlice y) = 1) ∧
    EqOn (cutConfig t B (B.bundle.act B.bundle (castBack t B z) z))
      (rep t B z) (halfOpen t.side) := by
  let k := tempGauge (cutConfig t B z)
  have hk : P0.GaugeOn P0 n k (slab t.side) :=
    gaugeOn_tempGauge (regular hR hw hz)
  have sub := halfOpen_subset_domain hw
  have hg {p} (hp : p ∈ halfOpen t.side) : P0.SmoothBundleMapWithin P0 n k t.domain p :=
    (hk.smoothBundleMapOn _ (halfOpen_subset_slab hp)).mono_of_mem_nhdsWithin
      (mem_of_superset (halfOpen_mem_nhdsWithin hw hp) halfOpen_subset_slab)
  have ha {p} (hp : p ∈ halfOpen t.side) :
      B.bundle.SmoothBundleMapAt B.bundle n (castBack t B z) (t p) :=
    (ha_uncutH_iff hR.tube hR.bundle hR.bundle _ k (sub hp)).mpr
      (smoothFrameWithin_one.mp (hg hp).smoothFrameWithin)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (ha hp).smoothBundleMapWithin
  · rintro _ ⟨p,hp,rfl⟩
    apply uncutH_rot rfl
    rw [t.inv_embedding (sub hp)]
    exact hk.rotationBundle p (halfOpen_subset_slab hp)
  · intro y
    rw [castBack, Tube.centralSlice, uncutH, t.inv_embedding (t.centralSlice_domain y),
      tempGauge_start]
    simp
  · intro p hp
    have h1 : 1 ≤ n := le_trans (by decide) hn
    have e : cutH t B B (castBack t B z) =ᶠ[𝓝[t.domain] p] k :=
      eventually_nhdsWithin_of_forall (fun _ h => cutH_uncutH t B B k h)
    rw [cutConfig_act hR.tube hR.bundle hR.bundle (sub hp) ((ha hp).of_le h1),
      actWithin_congr (sub hp) e rfl]
    exact (actWithin_mono (halfOpen_subset_slab hp) (ud_slab _) t.uniqueDiffOnLeaves_domain
      (mem_of_superset self_mem_nhdsWithin (slab_subset_domain hw)) ((hg hp).of_le h1) _).symm

omit hn [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem xo_of_cut {z : Configuration X} {Z : Configuration Cyl}
    (he : EqOn (cutConfig t B z) Z (halfOpen t.side))
    (hz : SmoothOn ⊤ Z (halfOpen t.side)) : B.bundle.SmoothConfigOn ⊤ z V := by
  have hc : P0.SmoothConfigOn ⊤ (cutConfig t B z) (halfOpen t.side) :=
    xo_iff_smoothOn.mpr (hz.congr he)
  rintro _ ⟨p,hp,rfl⟩
  have hd := halfOpen_subset_domain hw hp
  have ha := (xw_cutConfig_iff hR.tube hR.bundle hd).mp
    ((hc _ hp).mono_of_mem_nhdsWithin hd t.uniqueDiffOnLeaves_domain (ud_halfOpen _)
      (halfOpen_mem_nhdsWithin hw hp) regularWithin_one)
  exact ha.smoothConfigWithin ⟨p,hp,rfl⟩ (uniqueDiffOnLeaves_of_isOpen (isOpen_image_halfOpen hR.tube hw))
    ((hR.bundle.regular_bundle _).of_le le_top)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem finish {side : Side} (hs : t.side = side)
    {I : Type} {l : Filter I} {z : I → Configuration X}
    (hz : ∀ᶠ i in l, B.bundle.SmoothConfig n (z i))
    (h : TemporalGaugeSmooth l side (fun i => rep t B (z i))) :
    SeamConv t B l n z := by
  subst side
  obtain ⟨hev,Z,hZ⟩ := h
  have hc : P0.ConfigConvergesOn l ⊤ (fun i => rep t B (z i)) Z (halfOpen t.side) := by
    intro p hp
    exact xwParam_iff.mpr ((hZ p hp).mono (fun _ h => ⟨mem_univ _,h⟩))
  have hopen := isOpen_image_halfOpen hR.tube hw
  have sub := halfOpen_subset_domain hw
  refine ⟨V, fun i => castBack t B (z i), uncutConfig t B Z, hopen, ?_,
    image_mono sub, ?_, ?_⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨(0,y), seam_mem_halfOpen _ _, rfl⟩
  · filter_upwards [hz,hev] with i hi hs
    obtain ⟨ha,hb,he⟩ := transfer hR hw hn hi
    exact ⟨ha,hb,xo_of_cut hR hw he hs⟩
  · apply (configConvergesOn_cutConfig_iff hR.tube hR.bundle (ud_halfOpen _) sub hopen).mp
    exact hc.congr (hz.mono fun _ hi => (transfer hR hw hn hi).2.2)
      ((cutConfig_uncutConfig hR.tube hR.bundle Z).mono sub)

end Tube

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E'] [MeasurableSpace X']
    [T2Space X'] [SecondCountableTopology X'] [LocallyCompactSpace X'] [BorelSpace X'] [Unparameterized X']
    in
public theorem compact_edges {n : ℕ∞} (hn : 6 ≤ n)
    {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
    {t' : Tube X' Tor3} {B' : FramedBundle X' Tor3 SpinGaugeGroup} {q' : Equation X'}
    (hR : CollarCompatible t B q) (hs : t.side = .neg) (hw : 1/8 < t.width)
    (hR' : CollarCompatible t' B' q') (hs' : t'.side = .pos) (hw' : 1/8 < t'.width)
    {K : Set TorusAngles} (hK : IsCompact K)
    {I : Type} {l : Ultrafilter I}
    {z : I → Configuration X} {z' : I → Configuration X'}
    {tx : Bool} {φ : TorusAngles} {θ : I → TorusAngles} {ρ : ℝ}
    (hi : ∀ᶠ i in (l : Filter I),
      B.bundle.SmoothConfig n (z i) ∧ q.operator B.bundle (z i) = 0 ∧
      B'.bundle.SmoothConfig n (z' i) ∧ q'.operator B'.bundle (z' i) = 0 ∧
      θ i ∈ K ∧
      ∃ h u v, Localization.Seam.BoundaryConditions tx φ (θ i) h u v ρ t B (z i) t' B' (z' i)) :
    SeamConv t B l n z ∧ SeamConv t' B' l n z' := by
  obtain ⟨C,hC⟩ := (hK.insert φ).exists_bound_of_continuousOn
    (f := id) continuousOn_id
  have h : ∀ᶠ i in (l : Filter I),
      TemporalGaugePair ρ C (rep t B (z i)) (rep t' B' (z' i)) := by
    filter_upwards [hi] with i hi'
    obtain ⟨hr,hop,hr',hop',hθ,d,u,v,he⟩ := hi'
    have hz := hr.of_le hn
    have hz' := hr'.of_le hn
    exact ⟨θ i, φ, hC _ (mem_insert_of_mem _ hθ), hC _ (mem_insert _ _),
      ok_rep hR hw hs hz hop he.exteriorSize, ok_rep hR' hw' hs' hz' hop' he.capSize, u,v,
      fun y => (congrFun he.exteriorTrace y).trans (trace_rep hR hw hz y),
      fun y => (congrFun he.capTrace y).trans (trace_rep hR' hw' hz' y),
      tx,d,he.parameterRange,he.test⟩
  obtain ⟨h1,h2⟩ := smoothing l h
  exact ⟨finish hR hw hn hs (hi.mono fun _ hz => hz.1) h1,
    finish hR' hw' hn hs' (hi.mono fun _ hz => hz.2.2.1) h2⟩

end Yamabe.TorusCap.Boundary.TemporalGauge

end
end OAI
