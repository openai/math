module

import OAI.NumberTheory.Langlands.StringDiagramTactic

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Tall

/-!
# High insertions in separated products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N] {X X' Y Y' Z Z' D E A B : N}

variable {c : Cost N} {f : Mor (X ⊗ₒ Y) Z} {e : ℝ}

def High (c : Cost N) (f : Mor (X ⊗ₒ Y) Z) (e : ℝ) : Prop :=
  ∃ v : Spigot Y, c.rank v.carrier = 1 ∧ c.loss (one f v.val) ≤ e

lemma High.mono (h : High c f e) {t : ℝ} (k : e ≤ t) : High c f t := by
  obtain ⟨v,r,g⟩ := h; exact ⟨v,r,g.trans k⟩

lemma high_tall (m : c.Meter) : High c f e ↔ Tall c f (c.rank X - e) := by
  constructor <;> rintro ⟨v,r,g⟩ <;> refine ⟨v,r,?_⟩
  · rw [Cost.loss,m.rank_tensor,r,mul_one] at g
    linarith
  · rw [Cost.loss,m.rank_tensor,r,mul_one]
    linarith

/-- A is the side slot. -/
lemma High.side (m : c.Meter) (h : High c f e) {g : Mor (X' ⊗ₒ Y) Z'}
    {a : Mor (A ⊗ₒ X) X'} {b : Mor (A ⊗ₒ Z) Z'}
    (ka : a.IsIso) (kb : b.IsIso)
    (k : a ▷ₐ Y ≫ₐ g = (tAssoc ..).hom ≫ₐ A ◁ₐ f ≫ₐ b) :
    High c g (c.rank A * e) := by
  obtain ⟨v,r,h⟩ := h
  refine ⟨v,r, ?_⟩

  have z : A ◁ₐ one f v.val ≫ₐ ((tAssoc ..).inv ≫ₐ b ▷ₐ _) =
      ((tAssoc ..).inv ≫ₐ a ▷ₐ _) ≫ₐ one g v.val := by
    rw [Mor.seq_assoc _ _ (one g _),one_left,k]
    unfold one
    strings
  have qa := ((tRight v.carrier).map_isIso ka)
  have qb := ((tRight v.carrier).map_isIso kb)
  have ia := (tAssoc A X v.carrier).inv_isIso.seq qa
  have t := mul_le_mul_of_nonneg_left h (m.rank_nonneg A)
  rw [←m.loss_wl,Cost.loss,m.cost_square ia ((tAssoc ..).inv_isIso.seq qb) z,
      m.rank_iso ia.iso] at t
  exact t

variable {α : Type} [DecidableEq α] {P Q R S T V W : Finset α} {b : Book N α}

lemma High.seq (m : c.Meter) (k : b.Valid W) {t : ℝ}
    (a : CatWords P Q S) (d : CatWords S R V) (g : CatWords Q R T)
    (u : V ⊆ W)
    (h : High c (b.mul P Q S) e)
    (l : High c (b.mul S R V) t) :
    High c (b.mul P T V) (e+t) := by
  rw [high_tall m] at h ⊢
  obtain ⟨v,r,l⟩ := l
  exact (h.right m (Right.book k a d g u v) r).mono (by linarith)

lemma High.empty (m : c.Meter) (k : b.Valid W) (a : P ⊆ W) : High c (b.mul P ∅ P) 0 := by
  rw [high_tall m,sub_zero]
  exact Tall.of_unit m b.unit (by rw [k.runit a]; exact IsoA.hom_isIso _)


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
