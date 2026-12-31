module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Graph and calibration consequences of ordinary coordinates
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {R : Arith} {B : Base} {F : LField}
variable {d : Data s R}

namespace Data.Good

variable (h : d.Good F)
variable {A C : Wire s} {M : Mat A.space C.space F}
include h

theorem between (ha : M.Admissible)
    (m n : Divisor s F) (hm : M.divisor ≤ n - m) :
    ((d.obj A).twist (d.twist m)).Integral ((d.obj C).twist (d.twist n)) (d.map A C M) := by
  have g := (h.budget (A:=A) (B:=C) (ha.budget.mono hm)).move (d.twist m)
  rwa [← h.twistLaw.add, sub_add_cancel] at g

variable [WireAPI]

theorem graph_bound (ha : M.Admissible) :
    ((-(d.obj A).rank * (M.divisor ⊔ 0).deg : ℝ) : EReal) ≤
      ((d.obj A).bip (d.obj C)).d (d.map A C M).graph :=
  h.height _ _ (ha.budget.mono le_sup_left) le_sup_right

theorem graph_rational (ha : M.Admissible) :
    ((d.obj A).bip (d.obj C)).Rational (d.map A C M).graph :=
  Arith.Bundle.d_ne_bot.mp (ne_of_gt ((EReal.bot_lt_coe _).trans_le (h.graph_bound ha)))

end Data.Good

theorem Realization.sp_prime [PathAPI] [WireAPI] (r : Realization s B)
    (p : Nat.Primes) (z : Arith.Specialization (B.prime p)) [z.Good]
    (h : ℝ) (hh : 0 < h) :
    z.sp 0 h (B.R.unit.bip B.R.unit) (r.map .one .one (primeScalar s p h)).graph =
      z.sp 0 h (B.R.unit.bip B.R.unit) (Mor.graph 0) := by
  let g := r.good ⊥
  obtain ⟨ha, eq⟩ := r.prime p h hh
  rw [z.sp_eq_spRat _ _ (g.graph_rational (A:=.one) (C:=.one) ha), z.sp_eq_spRat, eq]
  rw [← g.zero (A:=.one) (B:=.one) rfl]
  exact g.graph_rational (A:=.one) (C:=.one) (Mat.budget_zero rfl 0).admissible

end OAI.NumberTheory.Langlands.OC
