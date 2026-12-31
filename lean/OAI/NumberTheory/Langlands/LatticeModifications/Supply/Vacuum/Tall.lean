module

import OAI.NumberTheory.Langlands.StringDiagramTactic

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Wall

/-!
# High insertions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N] {X X' Y Y' Z Z' D E A B : N}

variable {f : Mor (X ⊗ₒ Y) Z} {z : Mor (Z ⊗ₒ D) (Z' ⊗ₒ D)}
  {c : Cost N} {e e' : ℝ}

section

variable (m : c.Meter)
include m

/-- Cost after a loss and two isomorphisms. -/
lemma cost_between {V W : N} (p : Mor X Y) (i : IsoA Y Z)
    (q : Mor Z V) (j : IsoA V W) :
    c.cost p - c.loss q ≤ c.cost (p ≫ₐ i.hom ≫ₐ q ≫ₐ j.hom) := by
  rw [←Mor.seq_assoc,←Mor.seq_assoc,m.cost_post _ j.hom_isIso]
  convert m.cost_seq (p ≫ₐ i.hom) q using 2
  rw [m.cost_post _ i.hom_isIso]

lemma right_cost {g : Mor (X ⊗ₒ Y') Z'} {y : Mor (Y ⊗ₒ D) (Y' ⊗ₒ D)}
    (k : (tAssoc ..).inv ≫ₐ f ▷ₐ D ≫ₐ z = one g y)
    (p : Mor A (Y ⊗ₒ D ⊗ₒ E)) (rE : c.rank E = 1) :
    c.cost (one f p) - c.loss z ≤ c.cost (one g (feed y (p ≫ₐ (tAssoc ..).inv))) := by
  rw [← right_one k]
  convert cost_between m (one f p) (tAssoc ..).symm (z ▷ₐ E) (tAssoc ..) using 2
  rw [m.loss_wr, rE, mul_one]
  rfl

lemma Left.cost {g : Mor (X' ⊗ₒ Y) Z'} (k : Left f g z)

    (p : Mor A (Y ⊗ₒ E)) (rE : c.rank E = 1) (rD : c.rank D = 1) :
    c.cost (one f p) - c.loss z ≤ c.cost (one g p) := by
  obtain ⟨a,h⟩ := k.lift p
  have l := cost_between m (one f p ▷ₐ D) (flip ..) (z ▷ₐ E) (flip ..).symm
  rw [m.loss_wr,m.cost_wr,rE,rD,mul_one,mul_one] at l
  change _ ≤ c.cost (_ ≫ₐ _ ≫ₐ _ ≫ₐ (flip ..).inv) at l
  rw [h] at l
  exact l.trans ((m.cost_seq_r ..).trans (by rw [m.cost_wr,rD,mul_one]))

end

def prependLeg (p : Mor A (Y ⊗ₒ E)) (D : N) : Mor (D ⊗ₒ A) (Y ⊗ₒ D ⊗ₒ E) :=
  D ◁ₐ p ≫ₐ (tAssoc ..).inv ≫ₐ (tBraid ..).hom ▷ₐ E ≫ₐ (tAssoc ..).hom


def past (X D A : N) : IsoA (X ⊗ₒ D ⊗ₒ A) ((X ⊗ₒ A) ⊗ₒ D) :=
  ((IsoA.refl _).tensor (tBraid ..)).trans (tAssoc ..).symm

lemma pad_one (f : Mor (X ⊗ₒ Y) Z) (p : Mor A (Y ⊗ₒ E)) (D : N) :
    one f (prependLeg p D) ≫ₐ (past ..).hom = (past ..).hom ≫ₐ one f p ▷ₐ D := by
  dsimp only [prependLeg,past,IsoA.trans,IsoA.tensor,IsoA.symm,IsoA.refl,one]
  strings

lemma pad_cost (m : c.Meter) (f : Mor (X ⊗ₒ Y) Z) (p : Mor A (Y ⊗ₒ E)) (rD : c.rank D = 1) :
    c.cost (one f (prependLeg p D)) = c.cost (one f p) := by
  rw [m.cost_square (IsoA.hom_isIso _) (IsoA.hom_isIso _) (pad_one ..), m.cost_wr,rD,mul_one]

def Tall (c : Cost N) (f : Mor (X ⊗ₒ Y) Z) (e : ℝ) : Prop :=
  ∃ v : Spigot Y, c.rank v.carrier = 1 ∧ e ≤ c.cost (one f v.val)

lemma Tall.mono (h : Tall c f e) (k : e' ≤ e) : Tall c f e' := by
  obtain ⟨v,r,g⟩ := h
  exact ⟨v,r,k.trans g⟩

namespace Tall

variable (m : c.Meter)
include m

lemma right {g : Mor (X ⊗ₒ Y') Z'} (k : Right f g z) (rD : c.rank D = 1)
    (h : Tall c f e) : Tall c g (e - c.loss z) := by

  obtain ⟨y,k⟩ := k
  obtain ⟨v,r,l⟩ := h
  have u := right_cost m k (prependLeg v.val D) r
  rw [pad_cost m _ _ rD] at u
  refine ⟨⟨_,_⟩, ?_, (sub_le_sub_right l _).trans u⟩
  change c.rank (D ⊗ₒ v.carrier) = 1
  rw [m.rank_tensor,r,rD,mul_one]

lemma left {g : Mor (X' ⊗ₒ Y) Z'} (k : Left f g z) (rD : c.rank D = 1)
    (h : Tall c f e) : Tall c g (e - c.loss z) := by
  obtain ⟨v,r,l⟩ := h
  exact ⟨v,r,(sub_le_sub_right l _).trans (k.cost m _ r rD)⟩

lemma unpost {p : Mor Z A} (h : Tall c (f ≫ₐ p) e) : Tall c f e := by
  obtain ⟨v,r,l⟩ := h
  rw [← one_post] at l
  exact ⟨v,r,l.trans (m.cost_seq_l ..)⟩

lemma rank (h : Tall c f e) : e ≤ c.rank Z := by
  obtain ⟨v,r,l⟩ := h
  exact l.trans ((m.cost_tgt _).trans (by rw [m.rank_tensor,r,mul_one]))

lemma of_unit (u : Mor (tUnit N) Y)
    (k : (X ◁ₐ u ≫ₐ f).IsIso) : Tall c f (c.rank X) := by
  refine ⟨⟨tUnit N,u ≫ₐ (tRUnit ..).inv⟩,m.rank_unit,?_⟩
  change _ ≤ c.cost (one f (u ≫ₐ _))

  have d : one f (u ≫ₐ (tRUnit ..).inv) =
      aid _ ≫ₐ (X ◁ₐ u ≫ₐ f) ≫ₐ (tRUnit ..).inv := by unfold one; strings
  rw [d,←Mor.seq_assoc,m.cost_post _ (IsoA.inv_isIso _),m.cost_post _ k,
      m.cost_aid,m.rank_tensor,m.rank_unit,mul_one]

end Tall


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
