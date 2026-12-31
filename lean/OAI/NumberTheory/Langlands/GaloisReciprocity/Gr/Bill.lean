module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Stages
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Algebra.BigOperators.Fin

/-!
# Histogram discrepancy pays for join defects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open Combinatorics.Langlands

variable {n : ℕ} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (c : RankStair n L) (k : Fin (n+1) → ℝ)

/-- Signed total histogram discrepancy along the chain. -/
def bill (x : L) : ℝ := ∑ j, (rk (x ⊓ c j) - k j * rk x)

theorem bill_bot : bill c k ⊥ = 0 := by simp [bill]

private def loadAt (x y z : L) : ℝ :=
  rk ((x ⊔ y) ⊓ z) + rk ((x ⊓ y) ⊓ z) - rk (x ⊓ z) - rk (y ⊓ z)

omit [CutOK L] in
private theorem load_gap (x y z : L) :
    loadAt x y z = gap ((x ⊔ y) ⊓ z) (x ⊓ z ⊔ y ⊓ z) := by
  have le : x ⊓ z ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
    sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
  rw [loadAt, gap, inf_eq_right.mpr le]
  have e := rk_sup_add_rk_inf (x ⊓ z) (y ⊓ z)
  rw [inf_inf_inf_comm, inf_idem] at e
  linarith only [e]

private theorem load_ge (x y : L) (i : Fin n) :
    gap (c.grade (x ⊔ y) i) (c.grade x i ⊔ c.grade y i) ≤ loadAt x y (c i.succ) := by
  rw [← gap_val, RankIcc.val_sup]
  simp only [RankStair.grade_val, grCut]
  rw [load_gap, sup_sup_sup_comm (x ⊓ _), sup_idem]
  exact (gap_sup₂ ..).trans (by simp)

/-- Join defect is paid for by supermodularity gain. -/
theorem bill_gap (x y : L) :
    gap (c.grade (x ⊔ y)) (c.grade x ⊔ c.grade y) ≤
      bill c k (x ⊔ y) + bill c k (x ⊓ y) - bill c k x - bill c k y := by
  have e : bill c k (x ⊔ y) + bill c k (x ⊓ y) - bill c k x - bill c k y =
      ∑ j, loadAt x y (c j) := by
    unfold bill
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [loadAt, sub_add_sub_comm, ← mul_add, rk_sup_add_rk_inf, mul_add]
    abel
  rw [e, Fin.sum_univ_succ, gap_pi]
  refine le_add_of_nonneg_of_le ?_ (Finset.sum_le_sum fun i _ => load_ge _ _ _ i)
  rw [load_gap]
  exact gap_nonneg ..

theorem bill_add (x y : L) :
    bill c k x + bill c k y ≤ bill c k (x ⊔ y) + bill c k (x ⊓ y) := by
  linarith only [(gap_nonneg ..).trans (bill_gap c k x y)]

theorem bill_sup {x y : L} (h : x ⊓ y = ⊥) :
    bill c k x + bill c k y ≤ bill c k (x ⊔ y) := by
  simpa only [h, bill_bot, add_zero] using bill_add c k x y

variable {c} {M : Type*} [CompleteLattice M] [Ranked M] {φ : L → M}

theorem Stages.bill (h : Stages c 1 φ) (x y : L) :
    gap (φ (x ⊔ y)) (φ x ⊔ φ y) ≤
      bill c k (x ⊔ y) + bill c k (x ⊓ y) - bill c k x - bill c k y := by
  obtain ⟨g, hg, e⟩ := h
  rw [← e, ← e, ← e, ← hg.sup, hg.gap, one_mul]
  exact bill_gap c k x y

theorem Stages.mono (h : Stages c 1 φ) : Monotone φ := by
  obtain ⟨g, hg, e⟩ := h
  intro x y le
  rw [← e, ← e]
  exact hg.mono (c.grade.monotone le)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
