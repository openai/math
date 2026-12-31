module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.Comparison
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Worksheet positivity

Mixed degree lower bounds for positive lines and ordered vertical
differences. Paper 4, `force:energy` and insertion arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worksheet

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Row : Type*} [Fintype Row]
  (W : Worksheet V Row)

/-- Mixed charges at a row are nonnegative in these entries. -/
def PositiveAt (C : Set V) (i : Row) : Prop :=
  ∀ L : List V, (∀ v ∈ L, v ∈ C) → 0 ≤ W.cup L i

/-- Positive entries globally. -/
def Positive (C : Set V) : Prop :=
  ∀ i, W.PositiveAt C i

variable {W} {i : Row} {C : Set V} {v w : V} {t : ℝ}

lemma PositiveAt.charge_nonneg (h : W.PositiveAt C i) (hv : v ∈ C) :
    0 ≤ W.charge v i :=
  h _ (fun _ hv' ↦ (List.mem_replicate.mp hv').2.symm ▸ hv)

lemma Positive.charge_nonneg (h : W.Positive C) (hv : v ∈ C) (i : Row) :
    0 ≤ W.charge v i :=
  (h i).charge_nonneg hv

private lemma peel (h : W.PositiveAt C i) (hv : v ∈ C) (ht : 0 ≤ t)
    (L K : List V) (hl : ∀ x ∈ L, x ∈ C ∧ x - t • v ∈ C) (hk : ∀ x ∈ K, x ∈ C) :
    t^L.length * W.cup (List.replicate L.length v ++ K) i ≤ W.cup (L ++ K) i := by
  induction L generalizing K with
  | nil => simp
  | cons x L ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    rw [List.length_cons, pow_succ', mul_assoc, List.replicate_succ,
      List.cons_append, List.cons_append]
    have peel := ih (v :: K) hl.2 (by simpa using And.intro hv hk)
    rw [W.cup_perm List.perm_middle, W.cup_perm (L := L ++ _) List.perm_middle] at peel
    apply (mul_le_mul_of_nonneg_left peel ht).trans
    rw [← W.cup_smul, ← sub_nonneg, ← W.cup_sub]
    apply h
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨hl.1.2, fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ (hl.2 x h).1) (hk x)⟩

/-- If positive lines dominating `t v` appear in each position,
their mixed charge is at least `t^d` times the charge of `v`. -/
lemma PositiveAt.charge_le_cup (h : W.PositiveAt C i) (hv : v ∈ C) (ht : 0 ≤ t)
    {L : List V} (hl : ∀ x ∈ L, x ∈ C ∧ x - t • v ∈ C) (len : L.length = W.d) :
    t^W.d * W.charge v i ≤ W.cup L i := by
  simpa [len, charge] using peel h hv ht L [] hl (by simp)

lemma PositiveAt.charge_le (h : W.PositiveAt C i) (hv : v ∈ C) (hw : w ∈ C)
    (hdiff : w - v ∈ C) : W.charge v i ≤ W.charge w i := by
  have l : ∀ x ∈ List.replicate W.d w, x ∈ C ∧ x - (1:ℝ) • v ∈ C := by
    intro x hx
    simpa [(List.mem_replicate.mp hx).2] using And.intro hw hdiff
  simpa [charge] using h.charge_le_cup hv zero_le_one l List.length_replicate

lemma Positive.energy_lower (h : W.Positive C)
    (hv : v ∈ C) (ht : 0 ≤ t) {a b : V}
    (ha : a ∈ C) (hb : b ∈ C) (ha' : a - t • v ∈ C) (hb' : b - t • v ∈ C)
    (hab : ∀ i, 0 ≤ W.eval i (b - a))
    (s : Finset Row) {r : ℝ} (hr : ∀ i ∈ s, r ≤ W.eval i (b - a)) :
    r * t ^ W.d * ∑ i ∈ s, W.charge v i ≤ W.energy a b := by
  apply W.le_energy
  intro k hk
  let L := List.replicate (W.d - k) a ++ List.replicate k b
  have hh (i : Row) : t^W.d * W.charge v i ≤ W.cup L i :=
    (h i).charge_le_cup hv ht
      (fun x hx ↦ (List.mem_append.mp hx).elim
        (fun h ↦ (List.mem_replicate.mp h).2.symm ▸ And.intro ha ha')
        (fun h ↦ (List.mem_replicate.mp h).2.symm ▸ And.intro hb hb'))
      (by simpa [L] using Nat.sub_add_cancel hk)
  have hpos (i : Row) := mul_nonneg (pow_nonneg ht W.d) (h.charge_nonneg hv i)
  rw [Finset.mul_sum]
  unfold pay
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ ↦ mul_nonneg (hab i) ((hpos i).trans (hh i))) |>.trans' _
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul (hr i hi) (hh i) (hpos i) (hab i)

end OAI.NumberTheory.Langlands.LatticeModifications.Worksheet
