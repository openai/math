module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.API
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Paying for oscillation of slab observables

The drift of a nonnegative convex observable squared pays for
squared oscillation divided by range; use the remainder of the
tangent line to its square.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk

def ConvexSeq (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i, i+2 ≤ n → 2 * f (i+1) ≤ f i + f (i+2)

namespace ConvexSeq
variable {n : ℕ} {f : ℕ → ℝ} (h : ConvexSeq n f)
include h

lemma slope {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    f (i+1)-f i ≤ f (j+1)-f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (by linarith [h j (by omega)])

lemma tangent {i j : ℕ} (hi : i < n) (hj : j ≤ n) :
    f i + (f (i+1)-f i)*((j:ℝ)-i) ≤ f j := by
  rcases le_total i j with hij | hij
  · induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), h.slope hij hj]
  · induction hij using Nat.decreasingInduction with
    | self => simp
    | of_succ j hij ih =>
      have e := ih (by omega)
      rw [Nat.cast_succ] at e
      linarith only [e, h.slope (show j ≤ i by omega) hi]

lemma le_max {i : ℕ} (hi : i ≤ n) : f i ≤ max (f 0) (f n) := by
  rcases hi.eq_or_lt with rfl | hi'
  · exact le_max_right ..
  rcases le_total 0 (f (i+1)-f i) with e | e
  · refine le_trans ?_ (le_max_right ..)
    nlinarith [h.tangent hi' le_rfl, show (i:ℝ) < n by exact_mod_cast hi']
  · refine le_trans ?_ (le_max_left ..)
    have t := h.tangent hi' (Nat.zero_le _)
    push_cast at t
    nlinarith [ show 0 ≤ (i:ℝ) by positivity]

lemma deviation (hf : ∀ i ≤ n, 0 ≤ f i) {i j : ℕ} (hi₀ : 0 < i) (hi : i < n) (hj : j ≤ n) :
    (f j - f i)^2 ≤ ((n:ℝ)-i)*(f 0)^2 + i*(f n)^2 - n*(f i)^2 := by
  let s := f (i+1)-f i
  let D (k : ℕ) := (f k)^2 - (f i)^2 - 2 * f i * s * ((k:ℝ)-i)
  have lo (k) (hk : k ≤ n) : (f k - f i)^2 ≤ D k := by
    unfold D s
    nlinarith only [mul_le_mul_of_nonneg_left (h.tangent hi hk) (hf i hi.le)]
  have nn (k) (hk : k ≤ n) : 0 ≤ D k := (sq_nonneg _).trans (lo k hk)
  have conv : ConvexSeq n D := by
    intro k hk
    have e := pow_le_pow_left₀ (mul_nonneg (by norm_num) (hf _ (by omega))) (h k hk) 2
    unfold D
    push_cast
    nlinarith only [e, sq_nonneg (f k - f (k+2))]
  have zero := nn 0 (by omega)
  have last := nn n le_rfl
  calc
    _ ≤ max (D 0) (D n) := (lo j hj).trans (conv.le_max hj)
    _ ≤ D 0 + D n := max_le (le_add_of_nonneg_right last) (le_add_of_nonneg_left zero)
    _ ≤ ((n:ℝ)-i) * D 0 + i * D n :=
      add_le_add
        (le_mul_of_one_le_left zero (by rw [le_sub_iff_add_le']; exact_mod_cast hi))
        (le_mul_of_one_le_left last (by exact_mod_cast hi₀))
    _ = _ := by unfold D; push_cast; ring

end ConvexSeq

namespace Test
variable {N : ℕ} (g : Node → ℕ → ℝ) (K : ℝ)

def potential (w : Node) : ℝ := (g w w.a + K)^2
def gain (w : Node) : ℝ := step (potential g K) w - potential g K w

variable {g K} (h : Test N g K)
include h

open Finset in
lemma total : ∑ r ∈ range N, ave r (gain g K) ≤ (2*K)^2 := by
  unfold gain
  rw [ave_telescope]
  refine (sub_le_self _ (sq_nonneg _)).trans (ave_le _ fun w hw => ?_)
  have b := abs_le.mp (h.bound w hw.le w.a (by have := w.add; omega))
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

lemma deviation {w : Node} (hw : w.depth < N) {i : ℕ} (hi : i ≤ w.depth) :
    (g w i - g w w.a)^2 ≤ (w.depth+2:ℝ) * gain g K w := by
  let x := g w.left w.left.a
  let y := g w.right w.right.a
  let f (j : ℕ) := (if j=0 then x else if j=w.depth+2 then y else g w (j-1)) + K
  have mid (j) (hj : j ≤ w.depth) : f (j+1) = g w j + K := by
    simp [f, show j ≠ w.depth+1 by omega]
  have zero : f 0 = x + K := by simp [f]
  have last : f (w.depth+2) = y + K := by simp [f]
  have nn (j : ℕ) (hj : j ≤ w.depth+2) : 0 ≤ f j := by
    refine neg_le_iff_add_nonneg.mp ?_
    split
    · exact (abs_le.mp (h.bound w.left (by simpa) _ (by simp))).1
    split
    · exact (abs_le.mp (h.bound w.right (by simpa) _ (by simp))).1
    exact (abs_le.mp (h.bound w hw.le _ (by omega))).1
  have conv : ConvexSeq (w.depth+2) f := by
    intro j hj
    have l : f j = (if j=0 then x else g w (j-1)) + K := by
      simp [f, show j ≠ w.depth+2 by omega]
    have r : f (j+2) = (if j=w.depth then y else g w (j+1)) + K := by simp [f]
    rw [mid j (by omega), l, r]
    unfold x y
    linarith only [h.convex w hw j (by omega)]
  have ha : w.a ≤ w.depth := by have := w.add; omega
  have e := conv.deviation nn (show 0 < w.a+1 by omega) (by omega) (show i+1 ≤ _ by omega)
  rw [zero, last, mid _ ha, mid _ hi, add_sub_add_right_eq_sub] at e
  push_cast at e
  rw [show (w.depth:ℝ)+2 - (w.a+1) = w.b+1 by linarith [w.add']] at e
  refine e.trans_eq ?_
  unfold x y gain step potential Node.probL Node.probR
  field_simp

lemma gain_nonneg {w : Node} (hw : w.depth < N) : 0 ≤ gain g K w :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.deviation hw le_rfl)) (by positivity)

lemma oscillation {w : Node} (hw : w.depth < N) {i j : ℕ} (hi : i ≤ w.depth) (hj : j ≤ w.depth) :
    (g w i - g w j)^2 ≤ 8 * ((w.depth:ℝ)+1) * gain g K w := by
  nlinarith only [h.deviation hw hi, h.deviation hw hj,
    mul_nonneg (Nat.cast_nonneg w.depth) (h.gain_nonneg hw),
    sq_nonneg (g w i + g w j - 2 * g w w.a)]

end Test
end OAI.NumberTheory.Langlands.LatticeModifications.Walk
