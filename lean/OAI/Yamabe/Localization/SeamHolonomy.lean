module

public import OAI.Yamabe.Localization.CollarGauge
public import OAI.Yamabe.Localization.CollarSolutions
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCompatibility
public import OAI.Yamabe.TorusCap.Slope.SlopeRoots
import OAI.Yamabe.Localization.CollarCompactness
import OAI.Yamabe.Localization.BoundaryCompactness
import OAI.Yamabe.TorusCap.DiskBundle.Tube
public import OAI.Yamabe.TorusCap.DiskBundle.Space

namespace OAI

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.SeamRestriction

open Manifolds Monopole TorusCap TorusCap.Boundary.Collar Set Filter Topology
open Manifolds.Bundle
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

abbrev capB : Bundle DiskBundle SpinGaugeGroup := 1

/-- Cuff and cap of a closed tiny-energy solution. -/
structure CapAndCollarData (L : ℝ) (p : Slope) (t : TorusAngles) (δ : ℝ)
    (w : Configuration Cyl) (y : Configuration DiskBundle) : Prop where
  collar : CollarSolution L δ w
  overlap : EqOn (cutConfig (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) y) w (DiskBundle.tube p).domain
  smooth : capB.SmoothConfig ⊤ y
  solves : (DiskBundle.equation p).operator capB y = 0
  bound : SmallEnergyOn (DiskBundle.equation p) capB y L δ univ

theorem open_collar : IsOpen cuffCore := isOpen_Ioo.prod isOpen_univ
theorem zero_collar (y : Tor3) : (0,y) ∈ cuffCore :=
  ⟨show (0 : ℝ) ∈ Ioo (-(1/5)) (1/5) from ⟨by norm_num, by norm_num⟩, trivial⟩

structure MatchingCollars (p : Slope) (t : TorusAngles) (l : Ultrafilter ℕ)
    (w : ℕ → Configuration Cyl) (y : ℕ → Configuration DiskBundle)
    (a : ℕ → Cyl → SpinGaugeGroup) (u : ℕ → DiskBundle → SpinGaugeGroup)
    (z : Configuration Cyl) (d : Configuration DiskBundle) : Prop where
  collar : GaugeConvergence cuffCore l w a z
  spin : ∀ x ∈ cuffCore, z.v x = 0
  flat : ∀ x ∈ cuffCore, trivialB.adjointGaugeBundle.curvature z.A x = 0
  gauges : ∀ᶠ i in l, capB.Gauge capB ⊤ (u i)
  conv : capB.ConfigConverges l ⊤ (fun i => capB.act capB (u i) (y i)) d
  seam :
    let unc := uncutH (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (DiskBundle.framedSpinBundle p t)
    ∃ b, GaugeOnCollar cuffCore ⊤ b ∧
      ∀ᶠ i in l, ∀ x ∈ (DiskBundle.tube p).seam, u i x = (unc b x)⁻¹ * unc (a i) x

variable {L : ℝ} {p : Slope} {t : TorusAngles}

private theorem CapAndCollarData.curvatureControlled {e w y} (h : CapAndCollarData L p t e w y)
    (he : e ≤ Patch.curvatureThreshold) :
    Patch.CurvatureControlled (DiskBundle.equation p) capB y L :=
  ⟨h.smooth, h.solves, fun x => h.bound.spin x trivial,
    fun _K hk => (h.bound.asd_int _ hk (subset_univ _)).trans he⟩

private theorem seam_iff (p : Slope) (x : DiskBundle) :
    x ∈ (DiskBundle.tube p).seam ↔ ¬ Inside x := by
  rw [DiskBundle.mem_tube_seam, DiskBundle.inside_iff, not_lt]
  exact ⟨Eq.ge, le_antisymm (DiskBundle.radius_val_mem x).2⟩

variable {l : Ultrafilter ℕ} {δ : ℕ → ℝ}
  {w : ℕ → Configuration Cyl} {y : ℕ → Configuration DiskBundle}

theorem patch_pair (ht : t ∈ p.labels)
    (hδ : Tendsto δ l (𝓝 0)) (h : ∀ i, CapAndCollarData L p t (δ i) (w i) (y i)) :
    ∃ a u z d, MatchingCollars p t l w y a u z d := by
  -- Patch the cuff; transport convergence to a seam neighborhood in cap.
  obtain ⟨a, z, ha, hc, hv, hf⟩ := collar_limit hδ (.of_forall fun i => (h i).collar)
  have hr : GaugeConvergence cuffCore l w a z := ⟨ha,hc⟩
  have hd := DiskBundle.collar_compatible (Slope.root_labels ht)
  obtain ⟨V,hV,hVs,hVg,hVc⟩ := hr.uncut open_collar zero_collar hd.tube hd.bundle
    (.of_forall fun i => (h i).overlap)
  -- Patch the cap with prescribed boundary gauge.
  have htame : ∀ᶠ i in l, Patch.CurvatureControlled (DiskBundle.equation p) capB (y i) L :=
    (hδ.eventually (gt_mem_nhds Patch.curvatureThreshold_pos)).mono fun i hi => (h i).curvatureControlled hi.le
  have hex := Patch.Uhlenbeck hd.bundle.regular_bundle hd.validEquation htame hV
    (fun x hx => hVs ((seam_iff p x).mpr hx)) hVg hVc isCompact_univ
  obtain ⟨j, hj, W, -, hW, u, d, harr, he⟩ := (ha.and hex).exists
  have : W = univ := Subset.antisymm (subset_univ _) hW
  subst W
  exact ⟨_, _, _, _, hr, hv, hf,
    harr.gauge.mono (fun _ => gaugeOn_univ.mp), harr.conv, a j, hj,
    he.mono fun _ hi x hx => hi x trivial ((seam_iff p x).mp hx)⟩

end Yamabe.Localization.Seam.SeamRestriction

end

end

end OAI
