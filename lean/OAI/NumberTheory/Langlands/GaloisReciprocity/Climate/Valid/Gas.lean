module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Price
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Normalized passive states
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid

open EN Fwd Physics

variable {S : Static} {C : Climate S} (h : C.Valid)
variable (W : Type) {A B : Alphabet}
include h

lemma gas_eq (x : State C.G A) :
    gas W C x = C.embed (dilate (temp W) x) :=
  (h.embed_dilate x _).symm

lemma gas_zero :
    gas W C (0 : State C.G A) = 0 := by
  have := h.cone
  rw [h.gas_eq, dilate_zero, h.embed_zero]

lemma dist_gas (x y : State C.G A) :
    dist (gas W C x) (gas W C y) = temp W * dist x y := by
  have := h.cone
  rw [h.gas_eq, h.gas_eq, h.dist_embed, dist_dilate _ _ (temp_nonneg W)]

lemma dist_gas_zero (x : State C.G A) :
    dist (gas W C x) 0 = temp W * dist x 0 := by
  simpa only [h.gas_zero] using h.dist_gas W x 0

lemma pairing_gas (x y : State C.G A) :
    pairing (gas W C x) (gas W C y) = temp W ^ 2 * pairing x y := by
  have := h.cone
  rw [h.gas_eq, h.gas_eq, h.pairing_embed, pairing_dilate _ _ (temp_nonneg W),
    pairing_dilate_right _ _ (temp_nonneg W), ← mul_assoc, ← pow_two]

lemma gas_push (g : A.Gate B) (x : State C.G A) :
    gas W C (push g x) = S.run g.port (gas W C x) := by
  have := h.cone
  rw [h.gas_eq, ← push_dilate, h.embed_push, h.gas_eq]

lemma gas_tens (x : State C.G A) (y : State C.G B) :
    gas W C (x ⊗ₑ y) = S.screen.adjoin (gas W C x) (gas W C y) := by
  have := h.cone
  rw [h.gas_eq, dilate_tens, h.embed_tens, h.gas_eq, h.gas_eq]
  rfl

lemma gas_warm (x : State C.G A) (t : ℝ) :
    gas W C (warm x t) = gas W C x + C.thermal A (t * temp W) := by
  have := h.cone
  rw [h.gas_eq, dilate_warm _ _ (temp_nonneg W), h.embed_warm, h.gas_eq, mul_comm t]

lemma gas_anchor (A : Alphabet) (t : ℝ) :
    gas W C (anchor C.G A t) = C.thermal A (t * temp W) := by
  have := h.cone
  rw [h.gas_eq, dilate_anchor _ _ _ (temp_nonneg W), mul_comm t]
  rfl

lemma pairing_gas_thermal (x : State C.G A) (t : ℝ) :
    pairing (gas W C x) (C.thermal A t) = t * (temp W * lon x) := by
  have := h.cone
  rw [h.gas_eq, thermal, h.pairing_embed, pairing_anchor, lon_dilate _ (temp_nonneg W)]

lemma plain_eq (x : State C.G A) (b : Ori) :
    plain W C b x = pole W b * (temp W * lon x) := by
  simpa only [plain, Score2.pairing_eq] using h.pairing_gas_thermal W x (pole W b)

lemma plain_low_eq (x : State C.G A) :
    plain W C .low x = temp W ^ 2 * lon x := by
  rw [h.plain_eq, pole, ← mul_assoc, ← pow_two]

lemma plain_high_eq (x : State C.G A) :
    plain W C .high x = -(temp W ^ 2 * lon x) := by
  rw [h.plain_eq, pole, neg_mul, ← mul_assoc, ← pow_two]

variable {W} [Finite W] [Nontrivial W]

lemma rate_word :
    temp W ^ 2 * rate C.G (WordLab W) = 1 := by
  rw [h.hasRate, one_mul]
  exact temp_sq_mul W

lemma rate_group (υ : Type) [Fintype υ] :
    temp W ^ 2 * rate C.G (GroupLab W υ) = Fintype.card υ := by
  rw [h.hasRate, one_mul]
  exact temp_sq_mul_card_fun W υ

lemma plain_low_warm (x : State C.G (WordLab W)) (t : ℝ) :
    plain W C .low (warm x t) = plain W C .low x + t := by
  rw [h.plain_low_eq, h.plain_low_eq, lon_warm, mul_add, mul_left_comm _ t, h.rate_word, mul_one]

lemma plain_high_warm (x : State C.G (WordLab W)) (t : ℝ) :
    plain W C .high (warm x t) = plain W C .high x - t := by
  rw [h.plain_high_eq, h.plain_high_eq, lon_warm, mul_add, mul_left_comm _ t, h.rate_word,
    mul_one, neg_add, sub_eq_add_neg]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid
