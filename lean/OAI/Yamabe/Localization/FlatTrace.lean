module
public import OAI.Yamabe.TorusCap.BoundaryHolonomySeam
public import OAI.Yamabe.TorusCap.BoundaryFieldOps
import OAI.Yamabe.Localization.FlatPullback
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.TorusCap.FluxCurvature
import OAI.Yamabe.TorusCap.Boundary.CollarCut
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms

namespace OAI

/-! # Flat limit trace and Dir invariance -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Filter Topology Set Manifolds Monopole TorusCap TorusCap.Boundary.Collar
open scoped Yamabe.NormedInstances

venues X E

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
  (ht : t.Regular) (hb : B.Compatible t)
  {W : Set X} (hw : IsOpen W) (inc : t.seam ⊆ W)
  {z : Configuration X}

include ht hb hw inc

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma seam_act_dir {g : X → SpinGaugeGroup}
    (hg : B.bundle.GaugeOn B.bundle ⊤ g W) (dir : ∀ y, g (t.centralSlice y) = 1) :
    configurationPointwiseTrace t B (B.bundle.act B.bundle g z) = configurationPointwiseTrace t B z := by
  have pe : Configuration.pull t.centralSlice (B.bundle.act B.bundle g z) = Configuration.pull t.centralSlice z := by
    funext y
    have hy : t.centralSlice y ∈ W := inc (t.centralSlice_mem y)
    have ha := (hg.smoothBundleMapOn.of_le (show (1 : ℕ∞) ≤ ⊤ from le_top) _ hy).smoothBundleMapAt (hw.mem_nhds hy)
    refine (Bundle.pullWithin_actWithin (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
      (ht.smooth_centralSlice.of_le le_top _) (mapsTo_univ _ _) ha z).trans ?_
    rw [show g ∘ t.centralSlice = 1 from funext dir, Bundle.actWithin_one]
  have a := slice_seam ht hb (B.bundle.act B.bundle g z)
  rw [pe, ← slice_seam ht hb] at a
  funext y
  apply TangentialFiber.ext
  · intro i
    rw [← sliceConnection_e, ← sliceConnection_e]
    exact DFunLike.congr_fun (congrArg Prod.fst (congrFun a y)) _
  · exact congrArg Prod.snd (congrFun a y)

omit hw [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma seam_flat
    (sm : ∀ x ∈ W, B.bundle.SmoothConfigAt ⊤ z x)
    (spin : ∀ x ∈ W, z.v x = 0)
    (flat : ∀ x ∈ W, B.bundle.adjointGaugeBundle.curvature z.A x = 0) :
    TorusCap.Flat (configurationPointwiseTrace t B z) := by
  have still (y : Tor3) : SpinlessFlatAt (1 : Bundle Tor3 SpinGaugeGroup)
      (Configuration.pair (sliceConnection (configurationPointwiseTrace t B z)) (fun v => (configurationPointwiseTrace t B z v).spinor)) y := by
    have hy := inc (t.centralSlice_mem y)
    have s : SpinlessFlatAt B.bundle z (t.centralSlice y) := ⟨sm _ hy,spin _ hy,flat _ hy⟩
    rw [slice_seam ht hb]
    exact (s.pull (ht.smooth_centralSlice y) hb.regular_bundle).act (hb.regular_bundle.pull ht.smooth_centralSlice) Bundle.regular_one
      hb.frame_mid.smoothBundleMap.inv
  have su : Smooth ⊤ (configurationPointwiseTrace t B z) := by
    let i : Tor3 → Cyl := fun y => (0,y)
    have hi : Smooth ⊤ i := smooth_const.prodMk smooth_id
    have hx : Smooth ⊤ (configurationLocal t B z ∘ i) := fun y =>
      ((smoothWithinAt_configurationLocal_iff ht hb (t.centralSlice_domain y)).mpr (sm _ (inc (t.centralSlice_mem y)))).comp
        (hi y) (fun v _ => t.centralSlice_domain v)
    have e : configurationPointwiseTrace t B z = BoundaryFiber.tanL ∘ (configurationLocal t B z ∘ i) :=
      funext (fun _ => (BoundaryFiber.tanL_apply _).symm)
    rw [e]
    exact (smooth_iff.mpr BoundaryFiber.tanL.contDiff).comp hx
  refine ⟨fun y => (still y).spin, ?_⟩
  intro i j y
  have f : (1 : Bundle Tor3 AdjointGaugeGroup).curvature (sliceConnection (configurationPointwiseTrace t B z)) y = 0 := by
    rw [← Bundle.adjointGaugeBundle_one]
    exact (still y).flat
  simpa [f] using (curvature_sliceConnection (su.of_le le_top) y i j).symm

end Yamabe.Localization.Seam.Frontier

end

end OAI
