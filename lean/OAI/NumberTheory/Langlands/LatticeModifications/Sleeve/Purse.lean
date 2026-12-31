module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Peel
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Numerical renewal through two vertical shifts
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LatticeModifications.Sleeve

open Cube
open scoped Ac

variable {C : Ac} [Abel C] (L : Length C ℝ)

section
variable {X Y Z : C}

/-- A pair of bumps on a vertical grade curve yields a purse: each of
the two maps captures essentially one strip of income r. -/
structure Purse (S : Sb Y) (p : Mor X Y) (q : Mor Z X) (r u : ℝ) : Prop where
  covers : p.range ≤ S
  lower : r - u ≤ L.rk (q ≫ₐ p)
  upper : L.rk q ≤ r + u
  ceiling : L.sb S ≤ r + u

variable {L} {S : Sb Y} {p : Mor X Y} {q : Mor Z X} {r u : ℝ}

namespace Purse

variable (h : Purse L S p q r u)
include h

lemma income : r - u ≤ L.sb p.range := h.lower.trans (L.rk_seq_le_right q p)

lemma balance : |L.sb S - r| ≤ u := by
  have low := h.income.trans (L.sb_mono h.covers)
  have high := h.ceiling
  rw [abs_le]
  constructor <;> linarith

lemma error_nonneg : 0 ≤ u := le_trans (abs_nonneg _) h.balance

lemma spill_of_push {Y' : C} (e : Mor Y Y') (T : Sb Y')
    (small : e.push p.range ≤ T) :
    L ((e.push S).defect T) ≤ 2 * u := by
  have f := L.sb_mono (le_inf h.covers (e.push_le_iff.mp small))
  rw [defect_back]
  linarith [h.ceiling, h.income]

lemma spill {X' Y' : C} (e : Mor Y Y') (d : Mor X X') (p' : Mor X' Y') (T : Sb Y')
    (comm : d ≫ₐ p' = p ≫ₐ e) (small : p'.range ≤ T) :
    L ((e.push S).defect T) ≤ 2 * u :=
  h.spill_of_push _ _ (by
    rw [← Mor.range_seq,← comm, Mor.range_seq]
    exact (p'.push_le_range _).trans small)

end Purse

end

/-- Slack needed in the layer-gap bound. -/
def cuff (n : ℕ) := ((Fintype.card (Vtx n) : ℝ) + 1) * 4

lemma cuff_two (n : ℕ) : 2 ≤ cuff n := by
  unfold cuff
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Vtx n))]

lemma cuff_pos (n : ℕ) : 0 < cuff n := lt_of_lt_of_le (by norm_num) (cuff_two n)

variable {n : ℕ} {X Y Z : Vtx n → C}
    (d : ∀ s t, Edge s t → Mor (X s) (X t))
    (e : ∀ s t, Edge s t → Mor (Y s) (Y t))
    (c : ∀ s t, Edge s t → Mor (Z s) (Z t))
    (p : ∀ s, Mor (X s) (Y s))
    (q : ∀ s, Mor (Z s) (X s))

theorem peelBound (S : ∀ s, Sb (Y s)) (k : ℕ)
    (pcom : ∀ s t ε, d s t ε ≫ₐ p t = p s ≫ₐ e s t ε)
    (qcom : ∀ s t ε, c s t ε ≫ₐ q t = q s ≫ₐ d s t ε)
    {r : Vtx n → ℝ} {u : ℝ} (price : ∀ s, Purse L (S s) (p s) (q s) (r s) u)
    (ks : demand X d (fun _ => ⊤) (fun _ => ⊥) k ≤
      supply X d (fun _ => ⊤) (fun _ => ⊥) k) :
    L (gap Y e S (fun _ => ⊥) k) ≤ cuff n * u := by
  apply (peel L d e c p q S k pcom qcom (fun s => (price s).covers) ks).trans
  have unn := (price (fun _ => false)).error_nonneg
  have bound {l : ℕ} {f : Layer n l → ℝ} (g : ∀ s, f s ≤ 2 * u) :
      ∑ s, f s ≤ ((Fintype.card (Vtx n) : ℝ) + 1) * (2 * u) := by
    apply (Finset.sum_le_sum (fun s _ => g s)).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    exact Nat.cast_le.mpr (Fintype.card_subtype_le _)
  refine (add_le_add (bound ?_) (bound ?_)).trans ?_
  · intro s; linarith [(price s).ceiling,(price s).lower]
  · intro s; linarith [(price s).upper,(price s).lower]
  · unfold cuff
    linarith
