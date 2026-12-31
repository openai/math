module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot.KnotTree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Difference denominators and interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Knot

open Polynomial Filter

variable {n : ℕ} {a b : Fin n}

private lemma diff_lt (h : a < b) : node b - node a ∣ lag n := by
  have factor : node b - node a = node a * (X^(b.val-a.val) - 1) := by
    rw [mul_sub, mul_one, node, node, ← pow_add]
    congr 2
    omega
  rw [factor]
  exact mul_dvd_mul (pow_dvd_pow X a.isLt)
    (dvd_pow_sub_one_of_dvd (Nat.dvd_factorial (by omega) (by omega)))

private lemma diff (ne : a ≠ b) : node b - node a ∣ lag n := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact diff_lt lt
  rw [← neg_sub, neg_dvd]
  exact diff_lt gt

private lemma eventual (p : WireZ) : ∀ᶠ e in atTop, Bulk e p := by
  obtain ⟨d,h⟩ := Bulk.finite p
  exact (eventually_ge_atTop d).mono fun _ he => h.mono he


theorem knots : Knots := by
  intro n
  have cost : ∀ᶠ e in atTop, ∀ a b : Fin n, a ≠ b →
      ∃ r, Bulk e r ∧ (node b - node a) * r = lag n := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun ne => ?_
    obtain ⟨r,hr⟩ := diff ne
    exact (eventual r).mono fun _ h => ⟨r,h,hr.symm⟩
  have nodes : ∀ᶠ e in atTop, ∀ a : Fin n, Bulk e (node a) :=
    eventually_all.mpr fun _ => eventual _
  obtain ⟨e,h,u,v⟩ := ((eventual (lag n)).and (nodes.and cost)).exists
  exact Jig.knots ⟨e,h,u,v _ _⟩

end Knot
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
