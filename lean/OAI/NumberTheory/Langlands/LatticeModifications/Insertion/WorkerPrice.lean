module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.ShopPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Terms
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic

/-!
# Pricing via worker samples
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

open Rates Set
open scoped Ac

variable {C : Ac} [Abel C] [Measured C]
    {X Y : C} {Z : Type*} {claim : Z → ℝ → ℝ → Prop}
    {mass : Z → ℝ} {H v W e t k : ℝ}

/-- Transport prices along comparisons. Requires the new reserve to
be an image of the old, and new source to dominate old source in a
common target. -/
lemma Invoice.transport {p : Z → ℝ → Sb X} {q : Z → ℝ → Sb Y}
    {X' Y' T : C} {p' : Z → ℝ → Sb X'} {q' : Z → ℝ → Sb Y'}
    {f : Mor X T} (g : Mor X' T) (h : Mor Y Y') (hf : f.Monic)
    (i : Invoice p q mass H e t claim) (he : 0 ≤ e)
    (src : ∀ x r, r ≤ H → f.push (p x r) = g.push (p' x r))
    (res : ∀ x r, r ≤ H → h.push (q x r) = q' x r) :
    Invoice p' q' mass H e t claim := by
  intro s l u a b c A B
  apply le_trans _ ((i s l u a b c A B).trans _)
  · refine mul_le_mul_of_nonneg_left (le_trans ?_ (h.gap_push ..)) he
    have eq (a : s → ℝ) (A : ∀ x, a x ≤ H) (l : s → ℝ) (x : s) :
        h.push (q x (a x - max (l x) 0)) = _ :=
      res x _ ((sub_le_self _ (le_max_right ..)).trans (A x))
    simp_rw [push_fin_sup, eq a (fun x => (A x).2), eq b (fun x => (B x).2)]
    exact le_rfl
  · refine add_le_add (le_trans ?_ (g.gap_push ..)) le_rfl
    simp_rw [push_fin_sup, ← fun x : s => src x _ (A x).2, ← fun x : s => src x _ (B x).2,
      ← push_fin_sup]
    rw [Mor.gap_gc, hf.pull_push]

lemma Invoice.mono {p : Z → ℝ → Sb X} {q : Z → ℝ → Sb Y} {e' t' : ℝ}
    (i : Invoice p q mass H e t claim) (m : ∀ x, 0 ≤ mass x)
    (he : e' ≤ e) (ht : t ≤ t') : Invoice p q mass H e' t' claim :=
  fun s l u a b c A B =>
    (mul_le_mul_of_nonneg_right he (gap_nonneg ..)).trans ((i s l u a b c A B).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg fun _ _ => m _))))

variable [TauDepth C] [SemTensor C]

lemma Terms.invoice {w : Z → Sb X} {B : FB C} (q : Z → ℝ → Sb (win W B))
    (m : Terms w v W e t claim) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (low : ∀ x r d, r ≤ H → 0 ≤ d → spend (v*d) (q x r) = q x (r-d))
    (bnd : ∀ x r, r ≤ H → thick (q x r) ≤ k * mass x) :
    Invoice (fun x r => (w x).tensor (q x r)) q mass H e (t * (k+k)) claim := by
  intro s l u a b c ha hb
  have dec (x : Z) (r d : ℝ) (hr : r ≤ H) :
      spend (v*d) (q x r) = q x (r - max d 0) := by
    rcases le_total d 0 with h|h
    · rw [max_eq_right h, sub_zero, spend_nonpos (mul_nonpos_of_nonneg_of_nonpos hv h)]
    · rw [max_eq_left h, low x r d hr h]
  have p := m s l u c B (fun x => q x (a x)) (fun x => q x (b x))
  simp_rw [fun x : s => dec x _ _ (ha x).2, fun x : s => dec x _ _ (hb x).2] at p
  refine p.trans (add_le_add le_rfl ?_)
  rw [mul_assoc, ← Finset.sum_attach s, s.attach_eq_univ, Finset.mul_sum (a := k+k)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) ht
  rw [add_mul]
  exact add_le_add (bnd x _ (ha x).2) (bnd x _ (hb x).2)

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
