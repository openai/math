module

public import OAI.Yamabe.Localization.SeamHolonomy
public import OAI.Yamabe.Localization.CoulombCorrection
public import OAI.Yamabe.Localization.GaugeReduction
public import OAI.Yamabe.TorusCap.Marking.LabelData
import OAI.Yamabe.TorusCap.Marking.LabelCapture
import OAI.Yamabe.Gauge.TraceComponent
import OAI.Yamabe.TorusCap.DiskBundle.SpinSolution
import OAI.Yamabe.Manifolds.Bundle.ConvergentFamilies
import OAI.Yamabe.Localization.FlatLimit
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Tube.Basic

/-!
Gauge alignment of the collar and cap traces in a marked bundle.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam.SeamRestriction

open Manifolds Monopole TorusCap TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge TorusCap.Marking
open Set Filter Topology Manifolds.Bundle
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

/-- Marking and core power constraints. -/
structure CorePowerConditions (L : ℝ) (p : Slope) (t : TorusAngles) (δ : ℝ)
    (w : Configuration Cyl) (y : Configuration DiskBundle) : Prop extends CapAndCollarData L p t δ w y where
  mark : Label.MarkedConfiguration p t y
  holonomyA : dist ((Label.holonomyPair y).1 ^ p.multiplicity) GaugeGroup.z ≤ δ
  holonomyB : dist (Label.holonomyPair y).2 1 ≤ δ

theorem slab_collar (side : Side) : slab side ⊆ cuffCore := by
  intro x hx
  refine ⟨?_, trivial⟩
  cases side <;>
    exact ⟨lt_of_lt_of_le (by norm_num) hx.1.1, lt_of_le_of_lt hx.1.2 (by norm_num)⟩

private theorem smooth_edge {a : Cyl → SpinGaugeGroup} {s : Set Cyl} (ha : SmoothOn ⊤ a s)
    (hs : ∀ y : Tor3, (0, y) ∈ s) : Smooth ⊤ (edge a) :=
  smoothOn_univ.mp (ha.comp (smoothOn_const.prodMk smoothOn_id) (fun _ _ => hs _))

private theorem cap_null {p : Slope} {t : TorusAngles}
    (htube : (DiskBundle.tube p).Regular) (hB : (DiskBundle.framedSpinBundle p t).Compatible (DiskBundle.tube p))
    {k : DiskBundle → SpinGaugeGroup} (hk : HomotopicToOne k) :
    HomotopicToOne (gaugePointwiseTrace (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) k) := by
  have hfr := (smooth_edge (smoothFrameOn_one.mp hB.smooth_frame) (DiskBundle.tube p).centralSlice_domain).continuous
  have h := hfr.comp (continuous_fst (Y := SpinGaugeGroup))
  exact without_expected_type
    (hk.comp htube.smooth_centralSlice.continuous).map
      (g := fun y x => (edge (DiskBundle.framedSpinBundle p t).frame y)⁻¹ * x * edge (DiskBundle.framedSpinBundle p t).frame y)
      ((h.inv.mul continuous_snd).mul h) (fun _ => by simp)

private theorem null_edge {a} (ha : GaugeOnCollar cuffCore ⊤ a) (hn : HomotopicToOne (edge a)) :
    ConnectedBoundaryGauge a := by
  let g : BoundaryGauges := Gauge.GaugeTrace.ofSmooth _ _
    (SpinGaugeGroup.smooth_vert.comp (smooth_edge ha.so zero_collar))
  have hp : ExtendsBoundaryGauge a g :=
    fun y => (SpinGaugeGroup.gauge_vert_of_rot_eq_one (ha.2 _ (zero_collar y))).symm
  exact ⟨g, g.mem_component_iff.mpr (hn.congr hp), hp⟩

variable {L : ℝ} {p : Slope} {t : TorusAngles} {l : Ultrafilter ℕ} {δ : ℕ → ℝ}
  {w : ℕ → Configuration Cyl} {y : ℕ → Configuration DiskBundle}
  {a : ℕ → Cyl → SpinGaugeGroup} {u : ℕ → DiskBundle → SpinGaugeGroup}
  {z : Configuration Cyl} {d : Configuration DiskBundle}

/-- After any fixed adjustment of cuff gauges, the limit is still flat. -/
private theorem flat_shift (h : MatchingCollars p t l w y a u z d)
    {g} (hg : GaugeOnCollar cuffCore ⊤ g) (x) (hx : x ∈ cuffCore) :
    trivialB.adjointGaugeBundle.curvature (adjust g z).A x = 0 := by
  have hz := (h.collar.conv.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)).limit
    regularOn_one (uniqueDiffOnLeaves_of_isOpen open_collar)
  have ha := ((hz x hx).smoothConfigAt (open_collar.mem_nhds hx)).A
  have hb : trivialB.adjointGaugeBundle.RegularWithin 2 univ x := regularWithin_one.push SpinGaugeGroup.adj
  have hu := (hg.1 x hx).smoothBundleMapAt (open_collar.mem_nhds hx)
  have he := curvatureWithin_gaugeWithin (mem_univ _) uniqueDiffOnLeaves_univ hb hb ha
    ((hu.push SpinGaugeGroup.adj).of_le le_top)
  have hf : trivialB.adjointGaugeBundle.curvatureWithin z.A univ x = 0 := h.flat x hx
  rw [hf, Alternating.map_zero_right] at he
  exact he

private theorem mark_cap (ht : t ∈ p.labels) (hδ : Tendsto δ l (𝓝 0))
    (hs : ∀ i, CorePowerConditions L p t (δ i) (w i) (y i))
    (h : MatchingCollars p t l w y a u z d) :
    ∃ k, capB.Gauge capB ⊤ k ∧ capB.act capB k d = DiskBundle.referenceConfiguration t ∧
      ∀ᶠ i in l, HomotopicToOne (k * u i) := by
  have root := Slope.root_labels ht
  obtain ⟨hv, hflat⟩ := smallEnergy_limitFlat regular_one (DiskBundle.collar_compatible root).validEquation hδ
    (.of_forall fun i => ⟨(hs i).smooth, (hs i).bound⟩) isOpen_univ
    (h.gauges.mono fun _ hi => hi.gaugeOn) h.conv
  exact without_expected_type Label.capture root l
    (h.gauges.mono fun i hi => ⟨(hs i).smooth, (hs i).mark, hi⟩)
    (h.conv.limit regular_one) h.conv.configFamilyAt
    (funext fun x => hflat x trivial) (funext fun x => hv x trivial)
    (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (hs i).holonomyA) hδ))
    (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (hs i).holonomyB) hδ))

/-- Uniform energy threshold for gauge alignment over a finite set of slopes. -/
theorem gaugedTrace {S : Set Slope} (hS : S.Finite) (L : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ p ∈ S, ∀ t ∈ p.labels, ∀ w y,
      CorePowerConditions L p t δ w y → HasGaugedTrace cuffCore ρ t w := by
  refine reduce hS (CorePowerConditions L) (fun _ t w _ => HasGaugedTrace cuffCore ρ t w) ?_
  intro p t ht l δ w y hδ hs
  -- Patch both, matching boundary gauge traces up to a fixed gauge.
  obtain ⟨a, u, z, d, h⟩ := patch_pair ht hδ (fun i => (hs i).toCapAndCollarData)
  obtain ⟨b, hb, hu⟩ := h.seam
  -- Mark the cap.
  obtain ⟨k, hk, href, hnull⟩ := mark_cap ht hδ hs h
  -- Shift the cuff, so now matching exactly at seam.
  have root := Slope.root_labels ht
  have hr := DiskBundle.collar_compatible root
  obtain ⟨g, hg, hmatch⟩ := exists_shift zero_collar hr.tube hr.bundle hk hb
  have he := hu.mono fun i hi => hmatch _ _ hi
  have shifted := h.collar.mul open_collar hg
  -- Coulomb and guard rectification applied to shifted sequence.
  apply shifted.gaugedTrace open_collar zero_collar (slab_collar _) (slab_collar _) hρ
  · filter_upwards [shifted.sound, hnull, he] with i hi hn he
    exact null_edge hi (he ▸ cap_null hr.tube hr.bundle hn)
  · intro x hx
    change SpinGaugeGroup.pos (g x) (z.v x) = 0
    rw [h.spin x hx, map_zero]
  · exact flat_shift h hg
  · have he' := shifted.shadow_eq open_collar zero_collar hr.tube hr.bundle
      (.of_forall fun i => (hs i).overlap) h.gauges h.conv hk he
    rw [he', href, DiskBundle.trX0_referenceConfiguration root]
    exact funext fun y => (referenceTrace_apply t y).symm

end Yamabe.Localization.Seam.SeamRestriction

end

end

end OAI
