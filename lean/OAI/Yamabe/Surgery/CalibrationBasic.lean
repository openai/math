module

public import OAI.Yamabe.Surgery.CalibrationPoint
import OAI.Yamabe.Surgery.CoframeWedgeGeometry

namespace OAI

/-!
# Basic algebra of representations and volume
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace SignedCalibration

section
variable (e f : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 3)

lemma flip_ofFrame :
    flip (ofFrame e f q l n) =
    ofFrame (conjPart e) (conjPart f) q l (conjPart n) := by
  simp only [flip, ofFrame, complexGram_conjPart, complexArea_conjPart, neg_add,
    image_conjPart_phaseOrbit, conjPart_complexWedge]

lemma pull_ofFrame (L : F →L[ℝ] E) :
    pull L (ofFrame e f q l n) =
    ofFrame (e.pull L) (f.pull L) q (l.pull L) (n.pull L) := by
  simp only [pull, ofFrame, Alternating.pull_add, pull_complexArea, image_pull_phaseOrbit, pull_complexWedge]
  rfl

lemma swap_complexWedge : f ⋏ᵢ e = -(e ⋏ᵢ f) := by
  simpa using complexWedge_comm f e

lemma ofFrame_swap :
    ofFrame f e q l (-n) = ofFrame e f q l n := by
  refine ofFrame_eq (z := -1) (add_comm (complexGram f) (complexGram e))
    (add_comm (complexArea f) (complexArea e)) (by simp) ?_ (by simp)
  simpa using swap_complexWedge e f

lemma ofFrame_phase {z z' : ℂ} (h : ‖z‖ = 1) (h' : ‖z'‖ = 1) :
    ofFrame (z • e) (z' • f) q l ((z*z') • n) = ofFrame e f q l n := by
  apply ofFrame_eq (z := z*z')
  · rw [complexGram_phase _ h, complexGram_phase _ h']
  · rw [complexArea_phase _ h, complexArea_phase _ h']
  · rw [norm_mul, h, h', one_mul]
  · rw [complexWedge_smul_left, complexWedge_smul_right, mul_smul]
  · rfl
end

lemma Representable.pull {w : SignedCalibration E} (h : w.Representable) (L : F →L[ℝ] E) :
    (w.pull L).Representable := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  rw [pull_ofFrame]
  exact rep_ofFrame ..

lemma Representable.flip {w : SignedCalibration E} (h : w.Representable) : w.flip.Representable := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  rw [flip_ofFrame]
  exact rep_ofFrame ..

variable (w : SignedCalibration E)

@[simp] lemma rep_forgetSign : w.forgetSign.Representable ↔ w.Representable := by
  refine ⟨?_, Representable.forgetSign⟩
  rintro ⟨u, h, hu⟩
  rcases forgetSign_eq_iff.mp hu with rfl | rfl
  · exact h
  · exact h.flip

@[simp] lemma rep_flip : w.flip.Representable ↔ w.Representable := by rw [← rep_forgetSign, forgetSign_flip, rep_forgetSign]
@[simp] lemma rep_signed (s : ℤ) : (signed s w).Representable ↔ w.Representable := by
  rw [← rep_forgetSign, forgetSign_signed, rep_forgetSign]

@[simp] lemma volume_flip : w.flip.volume = w.volume := by
  rw [volume, area_flip, Alternating.scalarWedge_neg_left, Alternating.scalarWedge_neg_right, neg_neg, volume]

@[simp] lemma volume_forgetSign : w.forgetSign.volume = w.volume := by
  have h : (Quot.out w.forgetSign).forgetSign = w.forgetSign := Quot.out_eq _
  change (Quot.out w.forgetSign).volume = _
  rcases forgetSign_eq_iff.mp h with h | h <;> simp [h]

@[simp] lemma volume_signed (s : ℤ) : (signed s w).volume = w.volume := by
  rw [← volume_forgetSign, forgetSign_signed, volume_forgetSign]

@[simp] lemma volume_pull (L : E →L[ℝ] F) (w : SignedCalibration F) :
    (pull L w).volume = w.volume.pull L := by
  rw [volume, volume, area_pull, Alternating.pull_smul, Alternating.pull_scalarWedge]

end SignedCalibration

namespace CalibrationClass

lemma Representable.pull {w : CalibrationClass E} (h : w.Representable) (L : F →L[ℝ] E) :
    (w.pull L).Representable := by
  obtain ⟨u, hu, rfl⟩ := h
  exact (hu.pull L).forgetSign

@[simp] lemma volume_pull (L : E →L[ℝ] F) (w : CalibrationClass F) :
    (pull L w).volume = w.volume.pull L := by
  induction w using inductionOn with
  | bolt u => rw [← SignedCalibration.forgetSign_pull]; simp

lemma volume_eq {w : CalibrationClass E} {a : Alternating E ℝ 2} (h : a ∈ w.axis) :
    w.volume = (1/2 : ℝ) • (a ⋏ᵣ a) := by
  induction w using inductionOn with
  | bolt u =>
    rw [SignedCalibration.volume_forgetSign]
    rw [SignedCalibration.axis_forgetSign, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · rfl
    · exact (SignedCalibration.volume_flip u).symm

end CalibrationClass
end Yamabe.Surgery

end

end OAI
