module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Picking a slope

Among the slopes over a finite field, choose one such that a prescribed
set of twice as many pairs
(1) projects onto more than half the line, and
(2) projects very few points to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Finset

namespace Slope

variable {F : Type*} [Field F]

def draw (a : F) (x : F × F) : F :=
  x.1 + a * x.2

variable [Fintype F] [DecidableEq F]

private def fiber (s : Finset (F × F)) (a : F) (z : F) :=
  #{x ∈ s | draw a x = z}

local notation "q" => Fintype.card F

omit [Fintype F] [DecidableEq F] in
private lemma unique {x y : F × F} (h : x ≠ y) {a b : F}
    (ha : draw a x = draw a y) (hb : draw b x = draw b y) : a = b := by
  unfold draw at *
  have h2 : x.2 ≠ y.2 := by
    intro he
    rw [he] at ha
    exact h (Prod.ext (add_right_cancel ha) he)
  apply mul_right_cancel₀ (sub_ne_zero.mpr h2)
  linear_combination ha - hb

private lemma slope_sum (x y : F × F) :
    (∑ a : F, if draw a x = draw a y then 1 else 0) ≤ 1 + if x = y then q else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [← card_filter, ite_eq_right h, add_zero, card_le_one]
  intro a ha b hb
  exact unique h (mem_filter.mp ha).2 (mem_filter.mp hb).2

variable (s : Finset (F × F))

private lemma point_sum (y : F × F) :
    ∑ a, fiber s a (draw a y) ≤ #s + q := by
  simp only [fiber, card_filter]
  rw [sum_comm]
  refine (sum_le_sum (fun x _ => slope_sum x y)).trans ?_
  by_cases h : y ∈ s <;> simp [sum_add_distrib, h]

private def en (a : F) := ∑ y ∈ s, fiber s a (draw a y)

omit [Fintype F] in
private lemma image_bound (a : F) :
    #s^2 ≤ #(s.image (draw a)) * en s a := by
  have h : ∀ x ∈ s, draw a x ∈ s.image (draw a) := fun _ => mem_image_of_mem _
  have he : en s a = ∑ z ∈ s.image (draw a), fiber s a z ^ 2 := by
    unfold en
    rw [← sum_fiberwise_of_maps_to' h (fiber s a)]
    simp [sq, fiber]
  rw [he, card_eq_sum_card_image (draw a) s]
  simpa [fiber] using sum_mul_sq_le_sq_mul_sq (s.image (draw a)) (fun _ => 1) (fiber s a)

private lemma en_sum :
    ∑ a, en s a ≤ #s * (#s + q) := by
  unfold en
  rw [sum_comm]
  simpa using sum_le_sum (s := s) (fun y _ => point_sum s y)

/-- Twice field size. -/
lemma exists_draw (hs : #s = 2 * q) :
    ∃ a : F,
      q < 2 * #(s.image (draw a)) ∧
      #{x ∈ s | draw a x = 0} ≤ 27 := by
  have hz : ∑ a, fiber s a 0 ≤ #s + q := by
    simpa [draw] using point_sum s (0,0)
  have h : ∑ a, (4 * en s a + q * fiber s a 0) ≤ ∑ _ : F, 27 * q := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    refine (add_le_add (Nat.mul_le_mul_left _ (en_sum s))
      (Nat.mul_le_mul_left _ hz)).trans ?_
    simp only [hs, sum_const, card_univ, smul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty h
  have hq : 0 < q := Fintype.card_pos
  refine ⟨a, ?_, ?_⟩
  · have he : 4 * en s a ≤ 27 * q := by omega
    by_contra! h
    have := Nat.mul_le_mul h he
    nlinarith [image_bound s a]
  · apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_comm q 27]
    exact (Nat.le_add_left ..).trans ha

lemma between {t : Finset (F × F)}
    (hst : s ⊆ t) (hs : #s ≤ 2 * q) (ht : 2 * q ≤ #t) :
    ∃ a : F,
      (∀ z : F, ∃ x ∈ t, ∃ y ∈ t, draw a x - draw a y = z) ∧
      #{x ∈ s | draw a x = 0} ≤ 27 := by
  obtain ⟨u,hsu,hut,hu⟩ := exists_subsuperset_card_eq hst hs ht
  obtain ⟨a,ha,n⟩ := exists_draw u hu
  refine ⟨a, ?_, (card_le_card (filter_subset_filter _ hsu)).trans n⟩
  intro z
  let v := u.image (draw a)
  let w := v.image (fun x => x + z)
  have hw : #w = #v := card_image_of_injective _ (fun _ _ => add_right_cancel)
  change q < 2 * #v at ha
  have hp : 0 < #(v ∩ w) := by
    have := card_union_add_card_inter v w
    have := card_le_univ (v ∪ w)
    omega
  obtain ⟨r,hr⟩ := card_pos.mp hp
  obtain ⟨hv,hv'⟩ := mem_inter.mp hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨_,h,eq⟩ := mem_image.mp hv'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact ⟨x, hut hx, y, hut hy, sub_eq_iff_eq_add'.mpr eq.symm⟩

end Slope
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
