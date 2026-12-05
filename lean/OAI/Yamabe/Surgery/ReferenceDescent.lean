module

public import OAI.Yamabe.Surgery.ReferenceDescentData
public import OAI.Yamabe.Surgery.BlockGeometry.Compatibility
public import OAI.Yamabe.Surgery.CalibrationAlmostKahlerData
import OAI.Yamabe.Surgery.BlockPoint.Area
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.BlockPoint.SeamStep
import OAI.Yamabe.Surgery.CalibrationPullback
import OAI.Yamabe.Surgery.CalibrationTorsion
import OAI.Yamabe.Manifolds.AtlasLocalDifferential

namespace OAI

/-!
# Descend unsigned geometry on blocks

Use core lifts pointwise; to see this works on a neighbourhood of the core,
use germ compatibility through the prescribed seam charts, even at corners.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Surgery.ReferenceConstruction

open Manifolds Filter Topology BlockPoint
open scoped Yamabe.NormedInstances

lemma block_iso {x} (hx : x ∈ core) : (diff blockMap x).IsInvertible :=
  ⟨((localDiffeomorphismAt_blockMap hx).of_le le_top).diffEquiv, rfl⟩

/-- Descend, given compatibilities across faces. -/
theorem transfer
    (w : ℝ → BlockPoint → SignedCalibration (TangentFiber BlockPoint))
    (compat : ∀ {e : Seam} {x}, x ∈ firstFace e → ∀ᶠ y in 𝓝 x, ∀ D,
      SignedCalibration.pullFamily (step e) w D y = (w D y).signed e.sign) :
    ∃ v, Descends w v := by
  -- Data `t` downstairs compatible with lift `z`.
  let good (z : BlockPoint) (D : ℝ) (t : CalibrationClass (TangentFiber blockManifold)) :=
    CalibrationClass.pull (diff blockMap z) t = (w D z).forgetSign
  -- Choose using lifts in the core.
  have pick (D : ℝ) (y : blockManifold) : ∃ t, ∃ z ∈ core, blockMap z = y ∧ good z D t := by
    obtain ⟨z, hz, rfl⟩ := blockMap_surjective y
    obtain ⟨t, ht⟩ := (CalibrationClass.pull_bijective (block_iso hz)).2 (w D z).forgetSign
    exact ⟨t, z, hz, rfl, ht⟩
  -- Compatibility invariant along face steps (as germs).
  have fw (e : Seam) (x : BlockPoint) (hx : x ∈ firstFace e) :
      ∀ᶠ z in 𝓝 x, good z = good (step e z) := by
    filter_upwards [compat hx, (invLocalDiffeomorphismAt_step hx).localDiffeomorphismAt.eventually,
      (localDiffeomorphismAt_blockMap (firstFace_subset_core e hx)).eventually,
      (blockMap_step hx).eventuallyEq_nhds]
      with z hz hs hb he
    have hf := (hb.congr he).of_comp_right hs
    funext D t
    have sq : diff blockMap z = diff blockMap (step e z) ∘L diff (step e) z :=
      (diff_congr he.symm).trans
        (diff_comp (hf.smoothAt.of_le le_top) (hs.smoothAt.of_le le_top))
    have compat_unsigned :
        CalibrationClass.pull (diff (step e) z) (w D (step e z)).forgetSign = (w D z).forgetSign :=
      (congrArg SignedCalibration.forgetSign (hz D)).trans (SignedCalibration.forgetSign_signed _ _)
    unfold good
    rw [sq, CalibrationClass.pull_comp, ← compat_unsigned]
    apply propext
    exact (CalibrationClass.pull_injective ⟨(hs.of_le le_top).diffEquiv, rfl⟩).eq_iff
  have bw (e : Seam) (x : BlockPoint) (hx : x ∈ secondFace e.dst) :
      ∀ᶠ z in 𝓝 x, good z = good (stepInv e z) := by
    have hh := mapsTo_stepInv e hx
    have h := invLocalDiffeomorphismAt_stepInv (e := e) hx
    filter_upwards [h.localDiffeomorphismAt.continuousAt.eventually (fw e _ hh), h.left] with z hz hleft
    exact (hz.trans (congrArg good hleft)).symm
  -- Hence compatible for all lifts near core.
  refine ⟨fun D y => (pick D y).choose, fun x hx => ?_⟩
  filter_upwards [blockMap_transfer (fun a b => good a = good b) (fun {_ _ _} => Eq.trans)
    (fun _ _ => .of_forall fun _ => rfl) fw bw hx] with z hz D
  change good z D (pick D (blockMap z)).choose
  obtain ⟨y, hy, heq, hgood⟩ := (pick D (blockMap z)).choose_spec
  rw [(hz y hy heq.symm).1]
  exact hgood

end Yamabe.Surgery.ReferenceConstruction

namespace Yamabe.Surgery

open ReferenceConstruction Manifolds Filter Topology BlockPoint
open scoped Yamabe.NormedInstances

/-- Unsigned geometry descends through the map from blocks to their quotient. -/
public theorem BlockGeometry.UniformBounds.exists_descends
    {B C η S R radius : ℝ} {w : ℝ → BlockPoint → SignedCalibration (TangentFiber BlockPoint)}
    (h : BlockGeometry.UniformBounds B C η S R radius w) :
    ∃ v, Descends w v ∧
      ∀ D x, CalibrationClass.RegularAt v D x ∧ (v D x).volume ≠ 0 ∧ (v D x).Bound B C := by
  obtain ⟨v, hv⟩ := transfer w (fun hx => h.step hx)
  refine ⟨v, hv, ?_⟩
  intro D x
  obtain ⟨z, hz, rfl⟩ := blockMap_surjective x
  have point := h.point D hz
  have key : CalibrationClass.pull (diff blockMap z) (v D (blockMap z)) = (w D z).forgetSign :=
    (hv z hz).self_of_nhds D
  refine ⟨?_, ?_, ?_⟩
  · apply (CalibrationClass.regular_pullFamily_iff (localDiffeomorphismAt_blockMap hz)).mp
    refine ⟨w, point.reg, ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually (hv z hz)] with p hp
    exact (hp p.1).symm
  · intro zero
    apply areaVolume_ne_zero z
    have eq := congrArg CalibrationClass.volume key.symm
    rw [SignedCalibration.volume_forgetSign, SignedCalibration.volume, point.area, CalibrationClass.volume_pull, zero] at eq
    exact eq
  · apply (CalibrationClass.bound_pull (block_iso hz) _).mp
    rw [key]
    exact point.bound.forgetSign

end Yamabe.Surgery

end
end OAI
