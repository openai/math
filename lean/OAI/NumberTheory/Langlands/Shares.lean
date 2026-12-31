module

public import OAI.NumberTheory.Langlands.Weight.RankedWeight
public import OAI.Combinatorics.Langlands.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted lists

Used notably for families of markers in Paper 7, for weighted lists of flags,
and for layers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

universe u

/-- A list shape with positive weights; needn't be normalized to total 1. -/
structure Shares where
  idx : Type u
  [fintype : Fintype idx]
  [nonempty : Nonempty idx]
  wt : idx → PosReal

attribute [instance] Shares.fintype Shares.nonempty
instance : CoeSort (Shares.{u}) (Type u) := ⟨Shares.idx⟩

namespace Shares

open Combinatorics.Langlands

variable (B : Shares)

/-- Weighted sum. -/
def avg (f : B → ℝ) : ℝ := ∑ i, B.wt i * f i

/-- Total weight. -/
def total : ℝ := ∑ i, (B.wt i).val

theorem avg_const (a : ℝ) : B.avg (fun _ => a) = B.total * a := by
  simp only [avg, total, Finset.sum_mul]

theorem total_pos : 0 < B.total :=
  Finset.sum_pos (fun i _ => (B.wt i).property) Finset.univ_nonempty

/-- Weighted copies of a lattice. -/
abbrev Power (L : Type*) := ∀ i : B, Weight (B.wt i) L

variable {L : Type*}

/-- Assemble a tuple in the weighted lattice. -/
def vec (f : B → L) : B.Power L := fun i => ⟨f i⟩

@[simp]
theorem vec_val (f : B → L) (i : B) : (B.vec f i).val = f i := rfl

@[simp]
theorem vec_eta (x : B.Power L) : B.vec (fun i => (x i).val) = x := rfl

variable [Lattice L] [Ranked L]

theorem rk_power (x : B.Power L) :
    rk x = B.avg (fun i => rk (x i).val) := by
  rw [rk_pi]; rfl

theorem gap_power (x y : B.Power L) :
    gap x y = B.avg (fun i => gap (x i).val (y i).val) := by
  rw [gap_pi]
  simp [avg]

theorem rdist_power (x y : B.Power L) :
    rdist x y = B.avg (fun i => rdist (x i).val (y i).val) := by
  rw [rdist_pi]
  simp [avg]

/-- `n` equally weighted slots. -/
@[reducible]
def uniform (n : ℕ+) : Shares where
  idx := Fin n
  nonempty := ⟨⟨0, n.pos⟩⟩
  wt _ := (⟨(n : ℕ), Nat.cast_pos.mpr n.pos⟩ : PosReal)⁻¹


@[simp]
theorem total_uniform (n : ℕ+) : (uniform n).total = 1 := by
  change (∑ _ : Fin n, ((n:ℕ):ℝ)⁻¹) = _
  simp [Nat.cast_ne_zero.mpr n.pos.ne']

end Shares

end OAI.NumberTheory.Langlands
