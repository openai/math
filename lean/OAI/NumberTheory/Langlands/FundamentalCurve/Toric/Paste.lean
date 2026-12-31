module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ManyTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PatchDegree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pasting lattices with scalar budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {ι : Type} [Fintype ι] {p : ι → R.Place}

structure Venue (p : ι → R.Place) : Prop where
  sep : Pairwise fun i j => (p i).Coprime (p j)
  mass : (∑ i, (p i).weight) = 1

variable (p)

def paste (A : R.Bundle) (x : ∀ i, (p i).Lat A) : Form A.gen :=
  A.patch p x Finset.univ

def fare (t : ℝ) := manyTwist p (fun _ => t)

namespace Venue
variable {p} (v : Venue p)
include v

theorem fare_deg (t : ℝ) : (fare p t).deg = t := by
  rw [fare, deg_manyTwist, ← Finset.sum_mul, v.mass, one_mul]

variable {A B : R.Bundle} {x : ∀ i, (p i).Lat A} {y : ∀ i, (p i).Lat B}

theorem budget {f : Mor A.gen B.gen} (t : ℝ) (h : A.Integral B f)
    (k : ∀ i, (x i).form.Integral ((y i).form.shift (p i) t) f) :
    (paste p A x).Integral ((fare p t).form +ᵥ paste p B y) f := by
  classical
  let c (i) : R.UnitForm := (p i).path t
  have hc : PatchEdges p (fun S => (∑ i ∈ S, c i) +ᵥ B.patch p y S) := by
    intro S i
    dsimp only
    by_cases hi : i ∈ S
    · rw [Finset.insert_eq_of_mem hi]
      exact .refl ..
    rw [Finset.sum_insert hi, add_vadd]
    exact ((B.patch_edges p y S i).vadd _).trans (.shiftRight ..)
  rw [fare, manyTwist_apply, Twist.form_sum]
  refine (A.patch_edges p x).integral hc (fun _ _ _ _ ne => v.sep ne) ?_ ?_
  · simp; exact h
  · intro i _
    simp; exact k i

theorem integral {f : Mor A.gen B.gen} (h : A.Integral B f)
    (k : ∀ i, (x i).form.Integral (y i).form f) :
    (paste p A x).Integral (paste p B y) f :=
  A.patch_integral (fun _ _ _ _ ne => v.sep ne) _ h fun i _ => k i

variable (A B x y)

theorem paste_zero : paste p A (fun _ => 0) = A.form :=
  A.patch_zero (fun _ _ _ _ ne => v.sep ne)

theorem paste_tensor :
    paste p (A.tensor B) (fun i => (x i).tensor (y i)) =
      (paste p A x).tensor (paste p B y) :=
  A.patch_tensor (fun _ _ _ _ ne => v.sep ne) ..

theorem paste_deg :
    (paste p A x).deg = A.deg + ∑ i, (p i).weight * Ranked.rk (x i) := by
  rw [paste, Bundle.deg_patch _ _ (fun _ _ _ _ ne => v.sep ne)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Place.Lat.rank_eq, mul_div_cancel₀ _ (p i).weight_pos.ne']

variable {A x}

theorem upper (t : ℝ) (h : ∀ i, x i ≤ (p i).scalarLat A t) :
    (paste p A x).rep.Budget A (aid _) (fare p t) := by
  rw [Bundle.budget_form_iff, Form.form_rep, ← v.paste_zero A]
  apply v.budget _ A.integral_aid
  intro i
  rw [← Form.le_iff]
  exact h i

theorem lower (t : ℝ) (h : ∀ i, (p i).scalarLat A t ≤ x i) :
    A.Budget (paste p A x).rep (aid _) (fare p (-t)) := by
  rw [Bundle.budget_form_iff, Form.form_rep, ← v.paste_zero A]
  apply v.budget _ A.integral_aid
  intro i
  rw [← Form.le_iff]
  change A.form ≤ _
  have k : A.form.shift (p i) t ≤ (x i).form := h i
  simpa using Form.shift_mono (p i) k (le_refl (-t))

end Venue
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
