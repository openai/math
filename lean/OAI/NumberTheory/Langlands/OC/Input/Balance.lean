module

public import OAI.NumberTheory.Langlands.OC.Input.MeasuredStack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrincipalBudget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize

/-!
# Transporting to arbitrary budgets

Modulo the measured path, every divisor is principal. We build a
relation of agreement between a divisor and a twist by witnessing a
pair of mutually inverse scalars with required budgets and degrees.
This is visibly an additive relation. Clearing into the measured path
gives general budget compatibility, hence order compatibility. This
also proves uniqueness.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Input

open Arith Divisor

variable {s : Scale} {F : LField} {R : Arith} (d : Input s F R)
variable {A B C A' B' : Syntax} {M N : Mat (A.space s) (B.space s) F} {x y : s.ι → F}
variable {m n : Divisor s F} {D E : R.Twist}

structure Coin (x : s.ι → F) (m : Divisor s F) (D : R.Twist) : Prop where
  adelic : (Mat.scalar x).Budget m
  arithmetic : R.unit.Budget R.unit (d.stamp x) D

structure Balance (m : Divisor s F) (D : R.Twist) : Prop where
  deg : D.deg = m.deg
  coins : ∃ t x y, x * y = 1 ∧
    d.Coin x (m - d.pole t) (D - d.place.twist t) ∧
    d.Coin y (d.pole t - m) (d.place.twist t - D)

lemma coin_one : d.Coin 1 0 0 := by
  refine ⟨Mat.budget_scalar_one, ?_⟩
  rw [d.stamp_one]
  exact unit_budget_aid.mpr le_rfl

lemma balance_pole (t) : d.Balance (d.pole t) (d.place.twist t) :=
  ⟨by rw [d.place.deg_twist, d.pole_deg],
   t, 1, 1, mul_one _, by rw [sub_self, sub_self]; exact ⟨d.coin_one, d.coin_one⟩⟩

variable {d}

lemma Balance.neg (h : d.Balance m D) : d.Balance (-m) (-D) := by
  obtain ⟨t,a,b,r,x,y⟩ := h.coins
  refine ⟨by rw [Twist.deg_neg, deg_neg, h.deg], -t, b, a, (mul_comm ..).trans r, ?_⟩
  simpa only [pole, single_neg, d.place.twist_neg, neg_sub_neg] using And.intro y x

variable [AdeleBoxBound]

lemma Coin.mul (a : d.Coin x m D) (b : d.Coin y n E) :
    d.Coin (x*y) (m+n) (D+E) := by
  refine ⟨a.adelic.scalar_mul b.adelic, ?_⟩
  rw [d.stamp_mul a.adelic.admissible b.adelic.admissible]
  exact a.arithmetic.seq b.arithmetic

lemma Balance.add (h : d.Balance m D) (k : d.Balance n E) :
    d.Balance (m+n) (D+E) := by
  obtain ⟨t,a,b,r,x,y⟩ := h.coins
  obtain ⟨u,a',b',r',x',y'⟩ := k.coins
  refine ⟨by rw [Twist.deg_add, deg_add, h.deg, k.deg],
    t+u, a*a', b*b', by rw [mul_mul_mul_comm, r, r', one_mul], ?_⟩
  simpa only [pole, single_add, d.place.twist_add, add_sub_add_comm] using
    And.intro (x.mul x') (y.mul y')

variable (d)

lemma exists_balance_zero (h : m.deg = 0) : ∃ D, d.Balance m D := by
  obtain ⟨e,w,_,x,ne,hx⟩ := m.isRep.nonzero h.ge
  have a : (Mat.scalar x).Budget m := ⟨rfl,e,w,hx⟩
  have b := a.admissible.budget_inv
  rw [a.eq (Mat.scalar_ne (.of_forall ne)) h.le] at b
  have r : x * x⁻¹ = 1 := funext fun i ↦ mul_inv_cancel₀ (ne i)
  let j : IsoA (tUnit R.G) (tUnit R.G) :=
    ⟨d.stamp x, d.stamp x⁻¹,
     by rw [← d.stamp_mul a.admissible b.admissible, r, d.stamp_one],
     by rw [← d.stamp_mul b.admissible a.admissible, mul_comm, r, d.stamp_one]⟩
  obtain ⟨D,hD,ha,hb⟩ := principal_budget j
  refine ⟨D, hD.trans h.symm, 0, x, x⁻¹, r, ?_⟩
  rw [pole, single_zero, d.place.twist_zero, sub_zero, sub_zero, zero_sub, zero_sub]
  exact ⟨⟨a,ha⟩, b,hb⟩

lemma exists_balance (m) : ∃ D, d.Balance m D := by
  let t := m.deg / d.place.weight
  have e : (m - d.pole t).deg = 0 := by
    rw [deg_sub, pole_deg, mul_div_cancel₀ _ d.place.weight_pos.ne', sub_self]
  obtain ⟨D,h⟩ := d.exists_balance_zero e
  refine ⟨D + d.place.twist t, ?_⟩
  simpa only [sub_add_cancel] using h.add (d.balance_pole t)

def share (m : Divisor s F) : R.Twist := (d.exists_balance m).choose

lemma balance_share (m) : d.Balance m (d.share m) := (d.exists_balance m).choose_spec

lemma share_deg (m) : (d.share m).deg = m.deg := (d.balance_share m).deg

variable [R.NeutralTensor]

lemma path_budget {t} (h : M.Budget (d.pole t)) :
    (d.obj A).Budget (d.obj B) (d.frac A B M) (d.place.twist t) := by
  by_cases z : ∀ᶠ i in s.U, M i = 0
  · rw [d.frac_congr (N := 0) h.admissible z, d.frac_zero h.grade]
    exact Bundle.budget_bot
  have a := h.deg (Ultrafilter.eventually_not.mpr z)
  rw [d.pole_deg, mul_nonneg_iff_of_pos_left d.place.weight_pos] at a
  exact d.measured_budget a h

variable {d}

lemma Balance.budget (h : d.Balance m D) (k : M.Budget m) :
    (d.obj A).Budget (d.obj B) (d.frac A B M) D := by
  obtain ⟨t,a,b,r,x,y⟩ := h.coins
  have ay := y.adelic.smul k
  rw [sub_add_cancel] at ay
  have g := (x.arithmetic.scalarAction _).seq (d.path_budget ay)
  rw [← d.frac_smul x.adelic.admissible ay.admissible, smul_smul, r, one_smul,
    sub_add_cancel] at g
  exact g

lemma Balance.nonneg (h : d.Balance m D) (k : 0 ≤ m) : 0 ≤ D := by
  have t : R.unit.Budget R.unit (d.stamp 1) D :=
    h.budget (A := .unit) (B := .unit) (Mat.budget_scalar_one.mono k)
  rw [d.stamp_one] at t
  exact unit_budget_aid.mp t

lemma Balance.mono (h : d.Balance m D) (k : d.Balance n E) (a : m ≤ n) : D ≤ E :=
  sub_nonneg.mp (by
    rw [sub_eq_add_neg]
    exact (k.add h.neg).nonneg (by rwa [← sub_eq_add_neg, sub_nonneg]))

lemma Balance.share_eq (h : d.Balance m D) : d.share m = D :=
  le_antisymm ((d.balance_share m).mono h le_rfl) (h.mono (d.balance_share m) le_rfl)

variable (d)

lemma share_pole (t) : d.share (d.pole t) = d.place.twist t :=
  (d.balance_pole t).share_eq

lemma share_add (m n) : d.share (m+n) = d.share m + d.share n :=
  ((d.balance_share m).add (d.balance_share n)).share_eq

lemma share_neg (m) : d.share (-m) = -d.share m :=
  (d.balance_share m).neg.share_eq

lemma share_sub (m n) : d.share (m-n) = d.share m - d.share n := by
  rw [sub_eq_add_neg, share_add, share_neg, sub_eq_add_neg]

lemma share_zero : d.share 0 = 0 := by
  simpa only [pole, single_zero, d.place.twist_zero] using d.share_pole 0

lemma share_mono : Monotone d.share := fun _ _ ↦
  (d.balance_share _).mono (d.balance_share _)

lemma share_budget (h : M.Budget m) :
    (d.obj A).Budget (d.obj B) (d.frac A B M) (d.share m) :=
  (d.balance_share _).budget h

lemma stamp_budget (h : (Mat.scalar x).Budget m) :
    R.unit.Budget R.unit (d.stamp x) (d.share m) :=
  d.share_budget (A := .unit) (B := .unit) h

end Input
end OAI.NumberTheory.Langlands.OC
