module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance

/-!
# Testing plate dominance by sparse invoices
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate

open Mirror Filter

variable {I : Type} {U : UFrame I} {g : I → Gear} {B : ∀ i, (g i).N}
variable {S : Type*} {p : Crate U g S B} {a : S → ℝ}
variable {E J : Plate g B}

/-- Sparse upper approximation to a full plate. -/
lemma Full.approx (h : p.Full a E) (hp : p.Healthy) (ha : p.Room a)
    (ε : ℝ) (he : 0 < ε) :
    ∃ l, Sparse.Valid p l ∧ ∀ᶠ i in U.f,
      Langlands.gap (Sparse.meet p l a i) (E i) / p.cash i ≤ ε := by
  have ht : 0 < ε/3 := div_pos he (by norm_num)
  obtain ⟨l,v,c⟩ := hp.reaches_value ha _ ht
  have low := below_iff.mp (Sparse.small v h.pays) _ ht
  have top : ∀ᶠ i in U.f, p.cost E i ≤ p.value a + ε/3 :=
    (h.limit hp ha).eventually (ge_mem_nhds (lt_add_of_pos_right _ ht))
  refine ⟨l,v,?_⟩
  filter_upwards [low,c,top] with i lo ci hi
  let F := Sparse.meet p l a
  have eq : Langlands.gap (F i) (E i) / p.cash i =
      Langlands.gap (E i) (F i) / p.cash i + p.cost E i - p.cost F i := by
    rw [cost,cost, ← add_div, ← sub_div]
    simp only [Langlands.gap, top_inf_eq, inf_comm (E i) (F i)]
    ring
  dsimp only [F] at eq
  linarith

lemma Full.sparse_test (h : p.Full a E) (hp : p.Healthy) (ha : p.Room a) :
    p.Below J E ↔ ∀ l, Sparse.Valid p l → p.Below J (Sparse.meet p l a) := by
  refine ⟨fun b _ v => b.trans (Sparse.small v h.pays), ?_⟩
  intro k
  apply below_iff.mpr
  intro ε he
  obtain ⟨l,v,c⟩ := h.approx hp ha _ (half_pos he)
  filter_upwards [below_iff.mp (k l v) _ (half_pos he), c] with i first last
  apply le_trans (div_le_div_of_nonneg_right
    (gap_triangle _ (Sparse.meet p l a i) _) (p.cash_pos i).le)
  rw [add_div]
  exact (add_le_add first last).trans (add_halves ε).le

end OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate
