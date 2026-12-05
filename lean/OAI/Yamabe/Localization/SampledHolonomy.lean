module

public import OAI.Yamabe.Localization.SampledHolonomyDef
import OAI.Yamabe.Localization.AnnulusVolume
import OAI.Yamabe.Localization.HolonomyFrame
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.TorusCap.BoundaryHolonomySeam

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Holonomy.Transfer
open Set Filter
open Manifolds Monopole TorusCap Boundary.Collar
open scoped Yamabe.NormedInstances

section

venue X E4
variable {w : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}

/-- Frame test on the tube seam. -/
private noncomputable def seam (w : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) :
    FrameTest X Tor3 :=
  ⟨univ, w.centralSlice, fun y => (B.frame (0, y))⁻¹⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma regular_seam (h : CollarCompatible w B q) : (seam w B).Regular B.bundle :=
  ⟨uniqueDiffOnLeaves_univ, h.tube.smooth_centralSlice.smoothOn, h.bundle.frame_mid.smoothBundleMap.inv.smoothBundleMapOn⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private lemma seam_solder (h : CollarCompatible w B q) (y : Tor3) (v : Fin 3 → ℝ) :
    (seam w B).θ q.solderForm y v = Hexagonal.frameL (0, v) := by
  have hw : (cutQ w B.rotationBundle q).AgreesOn cylinderEquation w.domain := h.equation_on_collar
  rw [FrameTest.θ_apply]
  change SO4.gl (SpinGaugeGroup.rot (B.frame (0, y))⁻¹) (q.solderForm (w.centralSlice y) (Manifolds.diff w.centralSlice y v)) = _
  rw [map_inv, h.tube.diff_centralSlice]
  change (cutQ w B.rotationBundle q).solderForm (0, y) (0, v) = _
  rw [hw.theta (w.centralSlice_domain y)]
  rfl

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private lemma slice_eq (h : CollarCompatible w B q) (z : Configuration X) :
    sliceConnection (configurationPointwiseTrace w B z) = ((seam w B).configuration B.bundle z).A :=
  sliceConnection_seam h.tube h.bundle z

end

public theorem exterior_sampled (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, ExteriorSampled L η R := by
  filter_upwards [TorusAnnulus.small L hη] with R hR
  intro X _ _ _ _ _ _ _ _ _ _ _ o b q B z _ _ _ _ w hr hf hε he hw
  obtain ⟨c, hv, ht⟩ := he
  obtain ⟨y, hy⟩ := hR hr hf hε hv (regular_seam hw) rfl (fun y => (ht.ann y).symm)
    (fun y v => (seam_solder hw y v).trans (ht.solder y v).symm)
  refine ⟨y, fun i hi => ?_⟩
  rw [sliceHolonomy, slice_eq hw]
  exact hy i hi

end Yamabe.Localization.Holonomy.Transfer

end OAI

namespace OAI

namespace Yamabe.Localization.Holonomy
open Filter

/-- Specialization to pipe cut. -/
public theorem ExteriorHolonomy.sampled (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, ExteriorSampled L η R :=
  Transfer.exterior_sampled L hη

end Yamabe.Localization.Holonomy

end OAI
