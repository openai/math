module

public import OAI.Yamabe.Surgery.CalibrationData
import OAI.Yamabe.Surgery.CoframeWedgePoint

namespace OAI

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds Filter Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace SignedCalibration

/-! ## Constructor -/

section
variable (e f : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 3)

@[simp] lemma g_ofFrame : (ofFrame e f q l n).metric = complexGram e + complexGram f := rfl
@[simp] lemma q_ofFrame : (ofFrame e f q l n).weight = q := rfl
@[simp] lemma l_ofFrame : (ofFrame e f q l n).logDerivative = l := rfl
@[simp] lemma area_ofFrame : (ofFrame e f q l n).area = complexArea e + complexArea f := rfl
lemma phaseClass_ofFrame : (ofFrame e f q l n).phaseClass = phaseOrbit (e ⋏ᵢ f) n := rfl

@[simp] lemma rep_ofFrame : (ofFrame e f q l n).Representable := ⟨_, _, _, _, _, rfl⟩
end

lemma Representable.nonempty {w : SignedCalibration E} (h : w.Representable) :
    w.phaseClass.Nonempty := by
  obtain ⟨e, f, r, d, n, rfl⟩ := h
  rw [phaseClass_ofFrame]
  exact ⟨_, phaseOrbit_self _ _⟩

lemma ofFrame_eq {e f e' f' : Alternating E ℂ 1} {q : ℝ} {l : Alternating E ℝ 1}
    {n n' : Alternating E ℂ 3}
    (hg : complexGram e + complexGram f = complexGram e' + complexGram f')
    (ha : complexArea e + complexArea f = complexArea e' + complexArea f')
    {z : ℂ} (hz : ‖z‖ = 1) (hb : e ⋏ᵢ f = z • (e' ⋏ᵢ f')) (hn : n = z • n') :
    ofFrame e f q l n = ofFrame e' f' q l n' := by
  refine SignedCalibration.ext hg rfl rfl ha ?_
  rw [phaseClass_ofFrame, phaseClass_ofFrame, hb, hn, phaseOrbit_smul _ _ hz]

/-! ## Signs -/

variable (w : SignedCalibration E)

@[simp] lemma g_flip : w.flip.metric = w.metric := rfl
@[simp] lemma q_flip : w.flip.weight = w.weight := rfl
@[simp] lemma l_flip : w.flip.logDerivative = w.logDerivative := rfl
@[simp] lemma area_flip : w.flip.area = -w.area := rfl

@[simp] lemma flip_flip : w.flip.flip = w := by
  refine SignedCalibration.ext rfl rfl rfl (neg_neg _) ?_
  simp [flip, Set.image_image]

lemma signed_of_nonneg {s : ℤ} (h : 0 ≤ s) : signed s w = w := ite_eq_left h
lemma signed_of_neg {s : ℤ} (h : s < 0) : signed s w = w.flip := ite_eq_right (not_le.mpr h)
@[simp] lemma signed_one : signed 1 w = w := signed_of_nonneg _ zero_le_one
@[simp] lemma signed_neg_one : signed (-1) w = w.flip := signed_of_neg _ neg_one_lt_zero

lemma signed_flip (s : ℤ) : signed s w.flip = (signed s w).flip := by
  unfold signed; split <;> rfl

@[simp] lemma signed_signed (s : ℤ) : signed s (signed s w) = w := by
  unfold signed; split <;> simp

lemma signed_mul {r s : ℤ} (hr : r ≠ 0) (hs : s ≠ 0) :
    signed (r * s) w = signed r (signed s w) := by
  rcases lt_or_gt_of_ne hr with hr | hr <;> rcases lt_or_gt_of_ne hs with hs | hs
  · rw [signed_of_nonneg _ (mul_pos_of_neg_of_neg hr hs).le,
      signed_of_neg _ hr, signed_of_neg _ hs, flip_flip]
  · rw [signed_of_neg _ (mul_neg_of_neg_of_pos hr hs),
      signed_of_neg _ hr, signed_of_nonneg _ hs.le]
  · rw [signed_of_neg _ (mul_neg_of_pos_of_neg hr hs),
      signed_of_nonneg _ hr.le, signed_of_neg _ hs]
  · rw [signed_of_nonneg _ (mul_pos hr hs).le, signed_of_nonneg _ hr.le, signed_of_nonneg _ hs.le]

@[simp] lemma forgetSign_signed (s : ℤ) : (signed s w).forgetSign = w.forgetSign := by
  unfold signed; split <;> simp

@[simp] lemma g_signed (s : ℤ) : (signed s w).metric = w.metric := by unfold signed; split <;> rfl
@[simp] lemma q_signed (s : ℤ) : (signed s w).weight = w.weight := by unfold signed; split <;> rfl
@[simp] lemma l_signed (s : ℤ) : (signed s w).logDerivative = w.logDerivative := by unfold signed; split <;> rfl

lemma area_signed (s : ℤ) : (signed s w).area = if 0 ≤ s then w.area else -w.area := by
  unfold signed; split <;> rfl

/-! ## Pullbacks -/

section
variable (L : E →L[ℝ] F) (u : SignedCalibration F)

@[simp] lemma g_pull : (pull L u).metric = u.metric.pull L := rfl
@[simp] lemma q_pull : (pull L u).weight = u.weight := rfl
@[simp] lemma l_pull : (pull L u).logDerivative = u.logDerivative.pull L := rfl
@[simp] lemma area_pull : (pull L u).area = u.area.pull L := rfl

lemma pull_signed (s : ℤ) : pull L (signed s u) = signed s (pull L u) := by
  unfold signed
  split
  · rfl
  · exact pull_flip _ _

lemma forgetSign_pull : (pull L u).forgetSign = u.forgetSign.pull L := rfl
end

@[simp] lemma pull_id : pull (ContinuousLinearMap.id ℝ E) w = w := by
  refine SignedCalibration.ext rfl rfl rfl rfl ?_
  exact Set.image_id _

lemma pull_comp (M : F →L[ℝ] G) (L : E →L[ℝ] F) (u : SignedCalibration G) :
    pull (M ∘L L) u = pull L (pull M u) := by
  refine SignedCalibration.ext rfl rfl rfl rfl ?_
  simp only [pull, Set.image_image]
  rfl

lemma pull_injective {L : E →L[ℝ] F} (h : L.IsInvertible) :
    Function.Injective (pull L) := by
  apply Function.LeftInverse.injective (g := pull L.inverse)
  intro u
  rw [← pull_comp, h.self_comp_inverse, pull_id]

lemma pull_bijective {L : E →L[ℝ] F} (h : L.IsInvertible) :
    Function.Bijective (pull L) :=
  ⟨pull_injective h, fun v =>
    ⟨pull L.inverse v, by rw [← pull_comp, h.inverse_comp_self, pull_id]⟩⟩

/-! ## Forgetting the sign -/

@[simp] lemma g_forgetSign : w.forgetSign.metric = w.metric := rfl
@[simp] lemma q_forgetSign : w.forgetSign.weight = w.weight := rfl
@[simp] lemma l_forgetSign : w.forgetSign.logDerivative = w.logDerivative := rfl
lemma axis_forgetSign : w.forgetSign.axis = {w.area, -w.area} := rfl

lemma forgetSign_eq_iff {w v : SignedCalibration E} :
    w.forgetSign = v.forgetSign ↔ w = v ∨ w = v.flip := by
  constructor
  · intro h
    let R := CalibrationClass.lift (fun u => w = u ∨ w = u.flip)
      (fun u => by rw [flip_flip, or_comm])
    change R v.forgetSign
    rw [← h]
    exact Or.inl rfl
  · rintro (rfl | rfl) <;> simp

lemma Representable.forgetSign {w : SignedCalibration E} (h : w.Representable) :
    w.forgetSign.Representable := ⟨w, h, rfl⟩

end SignedCalibration

namespace CalibrationClass

variable (L : E →L[ℝ] F) (u : CalibrationClass F)

@[simp] lemma g_pull : (pull L u).metric = u.metric.pull L := by induction u using inductionOn; rfl
@[simp] lemma q_pull : (pull L u).weight = u.weight := by induction u using inductionOn; rfl
@[simp] lemma l_pull : (pull L u).logDerivative = u.logDerivative.pull L := by induction u using inductionOn; rfl

lemma axis_pull : (pull L u).axis = Alternating.pull L '' u.axis := by
  induction u using inductionOn with
  | bolt w =>
    rw [← SignedCalibration.forgetSign_pull, SignedCalibration.axis_forgetSign, SignedCalibration.axis_forgetSign, Set.image_pair]
    rfl

@[simp] lemma pull_id : pull (ContinuousLinearMap.id ℝ F) u = u := by
  induction u using inductionOn with
  | bolt w => rw [← SignedCalibration.forgetSign_pull, SignedCalibration.pull_id]

lemma pull_comp (M : F →L[ℝ] G) (L : E →L[ℝ] F) (u : CalibrationClass G) :
    pull (M ∘L L) u = pull L (pull M u) := by
  induction u using inductionOn with
  | bolt w => rw [← SignedCalibration.forgetSign_pull, SignedCalibration.pull_comp]; rfl

lemma pull_injective {L : E →L[ℝ] F} (h : L.IsInvertible) :
    Function.Injective (pull L) := by
  apply Function.LeftInverse.injective (g := pull L.inverse)
  intro u
  rw [← pull_comp, h.self_comp_inverse, pull_id]

lemma pull_bijective {L : E →L[ℝ] F} (h : L.IsInvertible) :
    Function.Bijective (pull L) :=
  ⟨pull_injective h, fun v =>
    ⟨pull L.inverse v, by rw [← pull_comp, h.inverse_comp_self, pull_id]⟩⟩

end CalibrationClass
end Yamabe.Surgery

end

end OAI
