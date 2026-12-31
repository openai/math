module

public import OAI.NumberTheory.Langlands.OC.Data.Good.RealizationBip
import OAI.NumberTheory.Langlands.OC.Space.SpaceRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Rank normalization on ordinary wires
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {R : Arith} {F : LField} {d : Data s R} (h : d.Good F)
variable {A B C A' B' : Wire s}

private lemma mat_emb {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (K : Type)
    [Field K] (g : Fintype.card α ≤ Fintype.card β) :
    ∃ m : Matrix β α K, m.transpose * m = 1 ∧ ∀ y x, m y x = 0 ∨ m y x = 1 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le g
  refine ⟨Matrix.of fun y x ↦ if e x = y then 1 else 0, ?_, ?_⟩
  · ext y x
    simp [Matrix.mul_apply,mul_ite,Matrix.one_apply]
  · intro y x
    simp only [Matrix.of_apply]
    split
    · exact .inr rfl
    · exact .inl rfl

namespace Data.Good
include h

lemma rank_mono_card (g : A.space.grade = B.space.grade)
    (k : ∀ᶠ i in s.U, Fintype.card (A.space.basis i) ≤ Fintype.card (B.space.basis i)) :
    (d.obj A).rank ≤ (d.obj B).rank := by
  classical
  have m (i) : ∃ m : Matrix (B.space.basis i) (A.space.basis i) F,
      Fintype.card (A.space.basis i) ≤ Fintype.card (B.space.basis i) →
      m.transpose * m = 1 ∧ ∀ y x, m y x = 0 ∨ m y x = 1 := by
    by_cases gi : Fintype.card (A.space.basis i) ≤ Fintype.card (B.space.basis i)
    · exact (mat_emb F gi).imp fun _ q _ ↦ q
    · exact ⟨0,fun p ↦ (gi p).elim⟩
  let M : Mat A.space B.space F := fun i ↦ (m i).choose
  have hm : M.Admissible :=
    (Mat.budget_of_01 g (k.mono fun i hi ↦ ((m i).choose_spec hi).2)).admissible
  have eq : d.map A B M ≫ₐ d.map B A M.transpose = aid _ := by
    rw [← h.seq hm hm.transpose, ← h.id]
    apply h.congr (hm.seq hm.transpose)
    filter_upwards [k] with i hi
    rw [Mat.id_apply]
    exact ((m i).choose_spec hi).1
  have mon : (d.map A B M).Monic := Mor.Monic.of_seq (g := d.map B A M.transpose) (by
    rw [eq]
    exact (Mor.IsIso.aid _).monic)
  exact (len R.G).monic_le mon

private lemma leaf_rank (A : Wire s) : (d.atom A.space).rank = (d.obj A).rank :=
  R.rank_iso ((d.atom A.space).mapIso (d.obj A) (h.compareLeaf A).symm)

private lemma calibration_grade (j : ℕ) :
    ∃ X : Space s, X.grade = j ∧ X.rank = 1 ∧ (d.atom X).rank = 1 := by
  induction j with
  | zero =>
    exact ⟨.unit s,rfl,Space.rank_unit _,(h.leaf_rank .one).trans R.rank_unit⟩
  | succ j ih =>
    obtain ⟨X,g,r,w⟩ := ih
    refine ⟨X.tensor (.reg s),congrArg Nat.succ g,?_,?_⟩
    · rw [Space.rank_tensor,r,Space.rank_reg,one_mul]
    · refine (h.leaf_rank (.pair (.leaf X) (.leaf (.reg s)))).trans ?_
      refine (R.rank_tensor (d.atom X).gen (d.atom (.reg s)).gen).trans ?_
      change (d.atom X).rank * (d.atom (.reg s)).rank = 1
      rw [w,h.rank_reg,one_mul]

lemma atom_rank (X : Space s) : (d.atom X).rank = X.rank := by
  refine Space.rank_unique (fun X ↦ (d.atom X).rank) (fun _ ↦ R.rank_nonneg _)
    (fun X Y ↦ h.rank_mono_card (A := .leaf X) (B := .leaf Y)) ?_ h.calibration_grade X
  intro Y Z g
  exact (R.rank_iso ((d.atom (Y.bip Z)).mapIso ((d.atom Y).bip (d.atom Z))
    (h.bipComparison (.leaf Y) (.leaf Z) g))).trans (R.rank_bip _ _)

lemma obj_rank (A : Wire s) : (d.obj A).rank = A.space.rank :=
  (h.leaf_rank A).symm.trans (h.atom_rank _)

lemma neutral_all_ranks (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : R.Bundle, C.Neutral ∧ C.rank = t := by
  obtain ⟨X,-,hx⟩ := Space.exists_rank s ht
  exact ⟨_,h.neutral X,(h.atom_rank X).trans hx⟩

end Data.Good

end OAI.NumberTheory.Langlands.OC
