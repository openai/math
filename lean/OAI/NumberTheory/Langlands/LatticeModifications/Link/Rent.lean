module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Talk
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Canvas.Votes
import Mathlib.Tactic.FieldSimp

/-!
# The normal part of a vote

An ideal vote splits into a tangential signature bill and a normal bill,
with a small margin of paired work done just to **equalize** the latter
bill. We set the resulting common supplemental slope to equal the
small base slope of our simplex. Then at every point where a ballot
is priced, the supplement can be added to the common ledger markup,
extending continuously off the hall via the gate/cap construction.
Credit covers the worst vote, and the contact fee ceiling accommodates
the whole ledger when strict room is available.

Everything in program units. This file does not prove availability
of votes at these prices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

variable {J C A I : Type*} [Fintype A]

namespace Simplex

variable (s : Simplex A) (w : A → ℝ)

open Classical in
/-- Panel slope of a vertex. -/
def slope (v : Option A) (i : A) : ℝ :=
  s.j * (s.a + if v = some i then 1 else 0) / w i

/-- Advance per unit time, worst case. -/
def due : ℝ :=
  s.j * (2 * s.a * Fintype.card A + 1)

def normal (d : A → ℝ) (v : Option A) : ℝ :=
  ∑ i, (s.slope w v i + s.slope w none i) * d i

lemma due_pos : 0 < s.due := mul_pos s.pos
  (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) s.common.le)
    (Nat.cast_nonneg _)) zero_lt_one)

lemma slope_none (i : A) : s.slope w none i = s.j * s.a / w i := by
  simp only [slope,reduceCtorEq,↓reduceIte,add_zero]


lemma slope_pos (v : Option A) (i : A) (hw : 0 < w i) :
    0 < s.slope w v i :=
  div_pos (mul_pos s.pos (add_pos_of_pos_of_nonneg s.common
    (by split <;> norm_num))) hw

lemma slope_le (v : Option A) (i : A) (ha : s.a ≤ 1) (hw : 0 < w i) :
    s.slope w v i ≤ 2 * (s.j / w i) := by
  rw [slope,← mul_div_assoc,mul_comm 2]
  apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left _ s.pos.le) hw.le
  split <;> linarith only [ha]

variable (hw : ∀ i, 0 < w i)
include hw

lemma slope_bias (z : A → ℝ) (v : Option A) :
    ∑ i, s.slope w v i * (w i * z i) = s.bias z v := by
  classical
  calc
    _ = ∑ i, s.j * (s.a * z i + (if v = some i then z i else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [slope, ← mul_assoc, div_mul_cancel₀ _ (hw i).ne',mul_assoc,add_mul]
      split <;> ring
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
      cases v <;> simp [bias, read]

lemma normal_eq (z d : A → ℝ) (D : ℝ)
    (hd : ∀ i, d i = w i * (D + z i)) (v : Option A) :
    s.normal w d v = D * s.normal w w v + s.bias z v + s.bias z none := by
  rw [normal,normal,← s.slope_bias w hw,← s.slope_bias w hw,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hd]; ring

lemma normal_le (v : Option A) : s.normal w w v ≤ s.due := by
  rw [s.normal_eq w hw (fun _ => 1) w 0 (fun _ => by ring) v]
  simp only [bias,due,zero_mul,zero_add,Finset.sum_const, Finset.card_univ,nsmul_eq_mul,
    mul_one,read,Option.elim_none,← mul_add]
  apply mul_le_mul_of_nonneg_left _ s.pos.le
  cases v <;> simp only [Option.elim] <;> linarith

end Simplex
open Insertion

namespace Dialect

variable [Fintype J] (P : Dialect J C A I)

/-- Make the ledger solvent. -/
def float : ℝ := P.D * P.due + P.j

def padded (w : A → ℝ) (tax : Option A → I → I → ℝ) :
    Canvas.Rate (Option A) I where
  credit := P.float
  advance v := P.D * P.normal w w v
  tax := tax

def weight : ℝ := ↑(Fintype.card J - P.d)

structure Taxes [LinearOrder I] (tax : Option A → I → I → ℝ) : Prop where
  equal (v i) : tax v i i = 0
  early (v i) {t} : i < t → P.T v i ≤ tax v i t
  late (v i) {t} : t < i → P.T v i ≤ tax v i t + P.T v t / 2

variable [LinearOrder J] [Fintype C] [LinearOrder C]



lemma padded_fits [LinearOrder I] (f : P.Fit) (unit : ↑(Fintype.card J) * P.σ = 1)
    (w : A → ℝ) (hw : ∀ i, 0 < w i) {tax} (t : P.Taxes tax) :
    P.Fits (P.padded w tax) where
  equal := t.equal
  early := t.early
  late := t.late
  balance k := by
    have d : 0 < P.D := by linarith only [f.depth]
    have fl : 0 < P.float := add_pos (mul_pos d P.due_pos) P.pos
    rw [Canvas.balance,sub_nonneg]
    calc
      _ ≤ ∑ _ ∈ k.paid, P.σ * P.float := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Canvas.coupon]
        refine (sub_le_self _ (mul_nonneg f.small_.step_nonneg (Nat.cast_nonneg _))).trans ?_
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (P.normal_le w hw _) d.le) (f.thresholds ..)) f.small_.sigma.le
      _ = ↑k.paid.card * P.σ * P.float := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ ↑(Fintype.card J) * P.σ * P.float := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.paid.card_le_univ) f.small_.sigma.le) fl.le
      _ = P.float := by rw [unit,one_mul]


omit [LinearOrder J] [LinearOrder C] in
lemma peak_le (f : P.Fit) (unit : ↑(Fintype.card J) * P.σ = 1) :
    P.peak P.float P.weight ≤
      P.D * (P.due + 5 * P.d * P.σ * P.j) + 5 * P.j := by
  have budget : P.weight ≤ ↑(Fintype.card J) := Nat.cast_le.mpr (Nat.sub_le ..)
  have e : ↑(Fintype.card J) * (2 * P.unit) = 2 * P.j := by
    rw [Dialect.unit, mul_left_comm,← mul_assoc _ P.σ,unit,one_mul]
  rw [peak,e]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right budget
    (mul_nonneg (by norm_num) (mul_nonneg f.small_.sigma.le P.pos.le)))) le_rfl).trans_eq ?_
  unfold Dialect.unit at e
  rw [e,float,offset,Dialect.unit]
  ring

lemma tab (f : P.Fit)
    (w : A → ℝ) (hw : ∀ i, 0 < w i) (tax : Option A → I → I → ℝ)
    (s : Speech A I) (d : A → ℝ) (hd : ∀ i, d i = w i * (P.D + s.z i))
    (k : Knot J C P.d) (t : J → I) :
    P.weight * (P.σ * P.bias s.z none) +
        ∑ j ∈ k.paid, P.wage (P.padded w tax) (P.bias s.z) s.x (k.vote j) (t j) =
      ∑ j ∈ k.paid, let v := (P.label (k.vote j)).1; let i := (P.label (k.vote j)).2
                      P.σ * (s.x v (t j) + tax v i (t j) + P.normal w d v) := by

  have e : P.weight = ↑k.paid.card := by
    rw [Knot.paid, Finset.card_compl,k.card_keep f.enough]
    rfl
  rw [e,← nsmul_eq_mul,← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Canvas.wage,padded,P.normal_eq w hw s.z d P.D hd]
  ring

end Dialect

end OAI.NumberTheory.Langlands.LatticeModifications.Link

