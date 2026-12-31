module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Axis
import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-!
# Accounting on the grid

The bill of a ticket is its round deficit less the cost allowance.
A wire repeated in proportion to distance pays for the squared-gap tax,
up to the repeated wire cost. Total tax on diagonals dominates edges.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Grid

open Finset

variable {K X Y : Type} [Field K] (R : Round K)

def Allowed (p : Price X K) (q : R.Place → Price X K) : Prop :=
  ∀ j, Local p (R.tariff j) (q j)

def bill (p : Price X K) (q : R.Place → Price X K) (x : Ticket X K) : ℝ :=
  ∑ j, R.weight j * deficit p (q j) (R.tariff j) x - R.cost x

def line (u v : X) : Ticket X K :=
  ⟨wire u v, wire_ne_zero _ _⟩

def rate : ℝ :=
  R.cost (line true false)

theorem line_cost (u v : X) : R.cost (line u v) = rate R := by
  let f : Bool → X := fun b => if b then u else v
  have h : (line true false).map f = (line u v : Ticket X K) :=
    Subtype.ext (relabel_wire _ _ f)
  rw [←h,R.cost_map]; rfl

variable {R}

theorem bill_map (p : Price Y K) (q : R.Place → Price Y K) (f : X → Y) (x) :
    bill R p q (x.map f) = bill R (p.along f) (fun j => (q j).along f) x := by
  simp only [bill,deficit_map,R.cost_map]

section Add

variable {p : Price X K} {q : R.Place → Price X K}
  (hp : p.Law .trivial) (hq : Allowed R p q)
include hp hq

theorem bill_mul (x y) : bill R p q (x*y) = bill R p q x + bill R p q y := by
  have d j : deficit p (q j) (R.tariff j) (x*y) =
      deficit p (q j) (R.tariff j) x + deficit p (q j) (R.tariff j) y := by
    rw [deficit,deficit,deficit,value_mul hp,value_mul (hq j).law,fee_mul]
    ring
  simp only [bill,d,mul_add,sum_add_distrib,R.cost_mul]
  ring

theorem bill_one : bill R p q 1 = 0 := by
  simpa using (bill_mul hp hq 1 1).symm

theorem bill_pow (x) (n : ℕ) : bill R p q (x^n) = n * bill R p q x := by
  induction n with
  | zero => simp [bill_one hp hq]
  | succ n ih => rw [pow_succ,bill_mul hp hq,ih,Nat.cast_succ,add_mul,one_mul]

theorem bill_prod {I : Type} (B : Finset I) (f : I → Ticket X K) :
    bill R p q (∏ i ∈ B, f i) = ∑ i ∈ B, bill R p q (f i) := by
  classical
  induction B using Finset.induction with
  | empty => simp [bill_one hp hq]
  | @insert i b hi ih => rw [prod_insert hi,sum_insert hi,bill_mul hp hq,ih]

end Add

variable [PseudoMetricSpace X]

def tax (R : Round K) (q : R.Place → Price X K) (u v : X) :=
  ∑ j, R.weight j * loss (q j) (R.tariff j) u v

section

variable {p : Price X K} {q : R.Place → Price X K}
  (hp : p.MetricLaw .trivial) (hq : Allowed R p q)
include hp hq

theorem Allowed.bound (j) (u v) :
    (q j).gap (R.tariff j) u v ≤ dist u v :=
  ((hq j).gap_le hp.toLaw (R.na j) u v).trans_eq (hp.gap_eq _ _)

theorem loss_nonneg (j) (u v) : 0 ≤ loss (q j) (R.tariff j) u v :=
  sub_nonneg.mpr (pow_le_pow_left₀ ((hq j).law.gap_nonneg _ _) (hq.bound hp j u v) _)

theorem tax_nonneg (u v) : 0 ≤ tax R q u v :=
  sum_nonneg fun _ _ => mul_nonneg (R.pos _).le (loss_nonneg hp hq ..)

theorem tax_paid (u v) {k c : ℝ} (hk : 0 ≤ k)
    (hc : k * (dist u v + dist u v) ≤ c * Real.log 2) :
    k * tax R q u v ≤ c * (bill R p q (line u v) + rate R) := by
  rw [bill,line_cost,sub_add_cancel,tax,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm k,mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (R.pos _).le
  have e (r : Price X K) τ (hr : r.Law τ) (hna : τ.side = 0) :
      value r (line u v) = r.gap τ u v * Real.log 2 := by
    rw [←WithBot.coe_eq_coe,←value_cast hr]
    exact price_wire _ _ hr hna
  rw [deficit,e _ _ hp.toLaw rfl,hp.gap_eq,e _ _ (hq j).law (R.na j),
    line,fee_wire (R.na j),sub_zero,←sub_mul,loss,sq_sub_sq,←mul_assoc,
    mul_comm (_ - _) (Real.log 2),←mul_assoc]
  have h := hq.bound hp j u v
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hk).trans hc)
    (sub_nonneg.mpr h)

end

variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
  {p : Price (ArraySpace I X) K}

theorem tax_slice (q : R.Place → Price (ArraySpace I X) K) (i x u v) :
    tax R (fun j => (q j).along (slice i x)) u v =
    tax R q (slice i x u) (slice i x v) := by
  simp only [tax,loss,Price.along_gap,slice_dist]

theorem grid_tax [Nonempty X] [CurvatureAPI] [ExtensionAPI]
    {q : R.Place → Price (ArraySpace I X) K}
    (hp : p.MetricLaw .trivial) (hq : Allowed R p q)
    (a : S → X) (B : Finset I) :
    ∑ s, ∑ i ∈ B, ∑ u : S×S,
      tax R q (slice i (base a s) (a u.1)) (slice i (base a s) (a u.2)) ≤
      Fintype.card (S×S) * ∑ s, tax R q (base a s) (tip a s) := by
  rw [sum_comm]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => tax_nonneg hp hq _ _)).trans ?_
  simp only [tax]
  conv_lhs =>
    enter [2,i]
    enter [2,s]
    rw [sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs =>
    rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [←mul_sum]
  rw [mul_left_comm _ (R.weight j)]
  exact mul_le_mul_of_nonneg_left (diagonal (hq j).law (R.na j) a) (R.pos _).le

end OAI.NumberTheory.Langlands.Tensor.Branching.Grid
