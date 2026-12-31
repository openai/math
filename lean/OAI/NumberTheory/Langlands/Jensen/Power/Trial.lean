module

public import OAI.NumberTheory.Langlands.Jensen.Tests
public import OAI.NumberTheory.Langlands.Rack.Side.SideOps
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# The gap to finitely many terminals

Paper 1 calculus:jensen proof. Work in either orientation. This loss
functional uses a fixed strike offset, not charged per letter; all
the operations remove rather than enlarge its effect.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Rack

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {Ω : Type*} {i : Side}

namespace Jensen.Power

structure Trial (Ω : Type*) where
  center : Ω
  terminals : Finset Ω
  nonempty : terminals.Nonempty
  slack : ℝ

def Trial.loss (P : Trial Ω) (i : Side) (x : Ω → S A) : ℝ :=
  i.gap (shift (x P.center) (-(i.orient P.slack))) (i.collect P.nonempty x)

variable (i)

section
variable {X : Type*} [Lattice X] [Ranked X] {x y z : X}

lemma gap_mono (h : i.LE x y) : i.gap x z ≤ i.gap y z := by
  cases i
  · exact gap_mono_left h z
  · exact gap_anti_right h z

lemma gap_anti (h : i.LE y z) : i.gap x z ≤ i.gap x y := by
  cases i
  · exact gap_anti_right h x
  · exact gap_mono_left h x

lemma gap_triangle (x y z : X) : i.gap x z ≤ i.gap x y + i.gap y z := by
  cases i
  · exact Langlands.gap_triangle ..
  · rw [add_comm]; exact Langlands.gap_triangle ..

lemma gap_bound (x y z : X) : i.gap (i.bound x y) z ≤ i.gap x z + i.gap y z := by
  cases i
  · have h := gap_sup_add_gap_inf x y z z
    rw [sup_idem] at h
    exact (le_add_of_nonneg_right (gap_nonneg ..)).trans h
  · have h := gap_sup_add_gap_inf z z x y
    rw [inf_idem] at h
    exact (le_add_of_nonneg_left (gap_nonneg ..)).trans h

lemma gap_collect {s : Finset Ω} (hs : s.Nonempty) (f : Ω → X) (z : X) :
    i.gap (i.collect hs f) z ≤ ∑ t ∈ s, i.gap (f t) z := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp [Side.collect_singleton]
  | cons a s h hs ih =>
    rw [Finset.sum_cons]
    simp only [Finset.cons_eq_insert, Side.collect_insert _ hs]
    exact (gap_bound ..).trans (add_le_add le_rfl ih)

lemma shift_bound [BT X] (x y : X) (r) :
    shift (i.bound x y) r = i.bound (shift x r) (shift y r) := by
  cases i
  · exact shift_sup ..
  · exact shift_inf ..

end

lemma bound_mul (x y : S A) (z : S B) :
    S.mul (i.bound x y) z = i.bound (S.mul x z) (S.mul y z) := by
  cases i
  · exact S.mul_sup_left ..
  · exact S.mul_inf_left ..

private lemma collect_sum (h : A.Same B) {s : Finset Ω} (hs : s.Nonempty)
    (x : Ω → S A) (y : Ω → S B) :
    i.collect hs (fun t => S.sum h (x t) (y t)) = S.sum h (i.collect hs x) (i.collect hs y) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp [Side.collect_singleton]
  | cons a s _ hs ih =>
    simp only [Finset.cons_eq_insert, Side.collect_insert _ hs, ih]
    cases i
    · exact (S.sum_sup ..).symm
    · exact (S.sum_inf ..).symm

namespace Trial

variable (P : Trial Ω)

lemma loss_bound (x y : Ω → S A) :
    P.loss i (fun t => i.bound (x t) (y t)) ≤ P.loss i x + P.loss i y := by
  simp only [loss, shift_bound]
  exact (gap_bound ..).trans <| add_le_add
    (gap_anti i <| i.collect_mono _ fun _ _ => i.le_bound_left ..)
    (gap_anti i <| i.collect_mono _ fun _ _ => i.le_bound_right ..)

lemma loss_act (x : Ω → S A) (e : A.Iso B) :
    P.loss i (fun t => S.act e (x t)) = P.loss i x := by
  have h (a b : S A) : S.act e (i.bound a b) = i.bound (S.act e a) (S.act e b) := by
    cases i
    · exact S.act_sup ..
    · exact S.act_inf ..
  simp only [loss]
  rw [← S.act_shift, ← i.map_collect _ i _ h x]
  cases i <;> exact S.gap_act ..

lemma loss_mul_comm (x : Ω → S A) (y : Ω → S B) :
    P.loss i (fun t => S.mul (x t) (y t)) = P.loss i (fun t => S.mul (y t) (x t)) := by
  rw [← P.loss_act _ _ (.mulComm ..)]
  simp only [S.act_mulComm]

lemma loss_mul_assoc {D} (x : Ω → S A) (y : Ω → S B) (z : Ω → S D) :
    P.loss i (fun t => S.mul (S.mul (x t) (y t)) (z t)) =
      P.loss i (fun t => S.mul (x t) (S.mul (y t) (z t))) := by
  rw [← P.loss_act _ _ (.mulAssoc ..)]
  simp only [S.act_mulAssoc]

lemma loss_mul_left (x : Ω → S A) (y : S B) :
    P.loss i (fun t => S.mul (x t) y) = P.loss i x := by
  simp only [loss]
  rw [← S.shift_mul, ← i.map_collect _ i (fun a => S.mul a y)
    (fun _ _ => bound_mul ..) x]
  cases i <;> exact S.gap_mul_left ..

variable {i P}

lemma loss_sum_le {x : Ω → S A} {y : Ω → S B} {r} (hx : P.loss i x ≤ r) (hy : P.loss i y ≤ r)
    (h : A.Same B) :
    P.loss i (fun t => S.sum h (x t) (y t)) ≤ r := by
  have e : h.sum.dim * P.loss i (fun t => S.sum h (x t) (y t)) =
      A.dim * P.loss i x + B.dim * P.loss i y := by
    simp only [loss, collect_sum, ← S.sum_shift]
    cases i <;> exact S.gap_sum ..
  apply le_of_mul_le_mul_left _ h.sum.dim_pos
  rw [e, Row.dim_sum, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx A.dim_pos.le)
    (mul_le_mul_of_nonneg_left hy B.dim_pos.le)

end Trial
end Jensen.Power
end OAI.NumberTheory.Langlands
