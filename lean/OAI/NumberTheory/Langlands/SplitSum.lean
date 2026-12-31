module

public import OAI.NumberTheory.Langlands.SplitCommute
public import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.Positivity

/-!
# Orthogonal sums and dilution

Orthogonal sum lemmas on signed readings of idempotents.
Also a quantitative amplification lemma: if we can establish a
pairing lower bound up to *leakage* along many auxiliary axes
separately (mutually orthogonal bounded mass) then we get a lower
bound without leakage, with an error decaying like one over the
square root of the number of auxiliaries. Uses that the rays being
averaged sit in a flat.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {R S I : Type*} [Ring R] {e : I → R}

lemma orth_notMem (he : OrthogonalIdempotents e) {i : I} {s : Finset I} (hi : i ∉ s) :
    OrthIdem (e i) (∑ j ∈ s, e j) := by
  classical
  exact ⟨he.idem i, he.isIdempotentElem_sum, he.mul_sum_of_notMem hi,
    by simp [Finset.sum_mul, he.mul_eq, hi]⟩

lemma orth_sum (he : OrthogonalIdempotents e) {p : R} (hp : IsIdempotentElem p)
    (h : ∀ i, OrthIdem (e i) p) (s : Finset I) : OrthIdem (∑ i ∈ s, e i) p :=
  ⟨he.isIdempotentElem_sum, hp, by simp [Finset.sum_mul, fun i => (h i).mul],
    by simp [Finset.mul_sum, fun i => (h i).rev]⟩

namespace SplitBook

open Langlands

variable [MetricSpace S] [Zero S] (P : SplitBook R S)

lemma rk_orth_sum (he : OrthogonalIdempotents e) (s : Finset I) :
    P.rk (∑ i ∈ s, e i) = ∑ i ∈ s, P.rk (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, P.rk_orth (orth_notMem he hi), ih]

variable [CAT0Cone S]

lemma pairing_orth_sum (he : OrthogonalIdempotents e) (x : S) (s : Finset I) :
    ∑ i ∈ s, pairing (P.pos (e i)) x ≤ pairing (P.pos (∑ i ∈ s, e i)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, P.pos_orth (orth_notMem he hi)]
    exact (add_le_add_right ih _).trans (pairing_coneAdd_ge ..)

variable {x : S} {p : R}

private lemma dilute_aux (he : OrthogonalIdempotents e)
    (hp : IsIdempotentElem p) (h : ∀ i, OrthIdem (e i) p)
    (hl : ∀ i, 0 ≤ pairing (P.pos (e i + p)) x) (s : Finset I) :
    0 ≤ pairing (coneAdd (P.pos (∑ i ∈ s, e i)) (dilate s.card (P.pos p))) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum := orth_sum he hp h s
    have h₁ := P.pos_parallel hp (h i).left (h i).symm.commute
    have h₂ := P.pos_parallel hp hsum.left hsum.symm.commute
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, P.pos_orth (orth_notMem he hi),
      Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ),
      ← (h₁.flat h₂).redistribute zero_le_one (Nat.cast_nonneg _),
      one_dilate, ← P.pos_orth (h i)]
    exact (add_nonneg (hl i) ih).trans (pairing_coneAdd_ge ..)

/-- Diluting leakage by many orthogonal copies. -/
theorem dilute [Fintype I] (he : OrthogonalIdempotents e)
    (hp : IsIdempotentElem p) (h : ∀ i, OrthIdem (e i) p)
    (hl : ∀ i, 0 ≤ pairing x (P.pos (e i + p)))
    {mass cap η : ℝ} (hm : ∀ i, P.rk (e i) ≤ mass) (hx : dist x 0 ^ 2 ≤ cap)
    (hη : 0 ≤ η) (hn : 0 < Fintype.card I) (hbig : mass * cap ≤ Fintype.card I * η ^ 2) :
    -η ≤ pairing x (P.pos p) := by
  let n : ℝ := Fintype.card I
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  let q := ∑ i, e i
  have low : 0 ≤ pairing (coneAdd (P.pos q) (dilate n (P.pos p))) x := by
    simpa [n, q] using dilute_aux P he hp h (fun i => pairing_comm x _ ▸ hl i) Finset.univ
  have hd : dist (P.pos q) 0 ^ 2 ≤ n * mass := by
    rw [P.pos_norm he.isIdempotentElem_sum.vreg, P.rk_orth_sum he]
    simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
  have product : dist (P.pos q) 0 * dist x 0 ≤ n * η := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine (mul_le_mul hd hx (sq_nonneg _) ((sq_nonneg _).trans hd)).trans ?_
    rw [mul_assoc, mul_pow, pow_two n, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbig hn'.le
  let y := dilate n (P.pos p)
  have dist_add : dist (coneAdd (P.pos q) y) y ≤ dist (P.pos q) 0 := by
    simpa using dist_coneAdd_le (P.pos q) y 0 y
  have cost := (le_abs_self _).trans <| (abs_pairing_sub_le (coneAdd (P.pos q) y) y x).trans
    ((mul_le_mul_of_nonneg_right dist_add dist_nonneg).trans product)
  rw [pairing_comm x, ← mul_le_mul_iff_right₀ hn', mul_neg, ← pairing_dilate _ _ hn'.le]
  exact neg_le_iff_add_nonneg'.mpr (low.trans (sub_le_iff_le_add.mp cost))

end SplitBook

end OAI.NumberTheory.Langlands
