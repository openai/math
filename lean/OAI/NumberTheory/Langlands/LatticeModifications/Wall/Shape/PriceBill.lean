module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cable.Teller
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Wiring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price

/-!
# Vertex and auxiliary prices from relative Picard fees

Reduction to the single-panel calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Cable
open scoped TensorProduct

variable {R : Roster} (S : Shape R) (i : R.I)
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (t : Teller R.p (S.gd ⊤) R.n R.E A)
    (f : (ℚ ⊗[ℤ] EPic (S.gd 1)) →ₗ[ℚ] A)

lemma val_pathPass_zero : t.val (S.pathPass i 0) = 0 :=
  t.refl

lemma val_pathPass_succ (j : (S.profile i).Leg) :
    t.val (S.pathPass i j.succ) =
      t.val (S.pathPass i j.castSucc) + t.val (S.edgePass i (.inl j)) := by
  calc
    _ = t.val (S.pathPass i j.castSucc) + t.val (S.movePass i (.inl j)) :=
      t.comp (S.narrow_path i _) (S.narrow_move i _)
    _ = _ := by
      congr 1
      rw [movePass, t.comp (S.narrow_before i _) (S.narrow_edge i _),
        t.zero (S.narrow_before i _), zero_add]

lemma val_tripPass : t.val (S.tripPass i) = ∑ j, t.val (S.edgePass i (.inl j)) := by
  rw [tripPass, t.comp (S.narrow_path i _) (S.narrow_last i), t.zero (S.narrow_last i), add_zero]
  simpa only [val_pathPass_succ, val_pathPass_zero, add_sub_cancel_left, sub_zero] using
    (sum_increments (fun v => t.val (S.pathPass i v))).symm

lemma teller_originCable
    (h : ∀ j, t.val (S.edgePass i (.inl j)) = - f (S.panelPrice ⟨i, .inl j⟩)) :
    t.bill (S.originCable i) = f (S.vertexPrice i 0) := by
  dsimp only [Teller.bill, originCable]
  rw [t.cast, val_tripPass, vertexPrice_zero, map_smul, map_sum]
  simp only [h, Finset.sum_neg_distrib, pow_one, smul_neg, neg_div, neg_smul]

lemma teller_vertexCable
    (h : ∀ j, t.val (S.edgePass i (.inl j)) = - f (S.panelPrice ⟨i, .inl j⟩))
    (v : (S.profile i).Vertex) :
    t.bill (S.vertexCable i v) = f (S.vertexPrice i v) := by
  rw [vertexCable, t.bill_place (S.narrow_origin i) (S.narrow_path i _) one_ne_zero]
  change _ - t.val (S.pathPass i v) = _
  induction v using Fin.induction with
  | zero => rw [val_pathPass_zero, sub_zero, S.teller_originCable i _ _ h]
  | succ j ih => rw [val_pathPass_succ, h, vertexPrice_succ, map_add, ← ih]; abel

lemma teller_auxCable (j : (S.profile i).Aux)
    (t : Teller R.p (S.gd ⊤) ((S.profile i).dim j + 1) Unit A)
    (h : t.val (S.edgePass i (.inr j)) = - f (S.panelPrice ⟨i, .inr j⟩)) :
    t.bill (S.auxCable i j) = f (S.auxPrice i j) := by
  erw [auxCable, t.bill_place narrow_one (S.narrow_auxPass i j) one_ne_zero,
    t.bill_one, auxPass, t.cast, movePass,
    t.comp (S.narrow_before i _) (S.narrow_edge i _), t.zero (S.narrow_before i _),
    zero_add, h, zero_sub, neg_neg, auxPrice]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
