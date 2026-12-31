module

import OAI.NumberTheory.Langlands.StringDiagramTactic

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Tall

/-!
# Pulling back a trim on the right
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N] {X X' Y Y' Z Z' D E A B : N}

variable {c : Cost N} {t : Option ℝ}

lemma ok_post (m : c.Meter) {p : Mor X Y} (h : OK c t p) (i : IsoA Y Z) :
    OK c t (p ≫ₐ i.hom) := by
  rcases h with ⟨q,h⟩ | ⟨s,rfl,h⟩
  · exact Or.inl ⟨i.inv ≫ₐ q, by rw [Mor.seq_assoc,← Mor.seq_assoc q,h,Mor.aid_seq,IsoA.inv_hom]⟩
  · right; refine ⟨s,rfl,?_⟩
    rw [Cost.deficit, m.cost_post _ i.hom_isIso, ← m.rank_iso i]
    exact h

lemma ok_wr (m : c.Meter) {p : Mor X Y} (h : OK c t p) (r : c.rank D = 1) :
    OK c t (p ▷ₐ D) := by
  rcases h with ⟨q,h⟩ | ⟨s,rfl,h⟩
  · exact Or.inl ⟨q ▷ₐ D, by rw [← wr_seq,h,tMap_aid]⟩
  · right; refine ⟨s,rfl,?_⟩
    rw [Cost.deficit,m.rank_tensor,m.cost_wr,r,mul_one,mul_one]; exact h

lemma ok_pull (m : c.Workshop) (f : Mor X Z) {p : Mor Y Z} (h : OK c t p) :
    ∃ (E W : N) (q : Mor W (X ⊗ₒ E)) (g : Mor W (Y ⊗ₒ E)),
      c.rank E = 1 ∧ c.Agree (q ≫ₐ f ▷ₐ E) (g ≫ₐ p ▷ₐ E) ∧ OK c t q := by

  rcases h with ⟨s,h⟩ | ⟨s,rfl,h⟩
  · refine ⟨tUnit N,_,aid _, (f ≫ₐ s) ▷ₐ _,m.rank_unit,Cost.Agree.of_eq m.toMeter ?_,
        Or.inl ⟨aid _,Mor.aid_seq _⟩⟩
    rw [Mor.aid_seq,←wr_seq,Mor.seq_assoc,h,Mor.seq_aid]
  obtain ⟨E,W,q,g,r,k,l⟩ := m.pull f p
  exact ⟨E,W,q,g,r,k,Or.inr ⟨_,rfl,l.trans h⟩⟩

def turn (p : Mor A (Y ⊗ₒ Z)) (i : IsoA Z Z') := p ≫ₐ Y ◁ₐ i.hom

lemma turn_one (f : Mor (X ⊗ₒ Y) D) (p : Mor A (Y ⊗ₒ Z)) (i : IsoA Z Z') :
    one f (turn p i) = one f p ≫ₐ D ◁ₐ i.hom := by
  unfold one turn
  strings

lemma turn_cost (m : c.Meter) (f : Mor (X ⊗ₒ Y) D) (p : Mor A (Y ⊗ₒ Z)) (i : IsoA Z Z') :
    c.cost (one f (turn p i)) = c.cost (one f p) := by
  rw [turn_one]; exact m.cost_post _ ((tLeft D).map_isIso i.hom_isIso)

/-- ((Y D) E) H → Y (D (E H)). -/
def reopen (Y D E H : N) : IsoA (((Y ⊗ₒ D) ⊗ₒ E) ⊗ₒ H) (Y ⊗ₒ D ⊗ₒ E ⊗ₒ H) :=
  (tAssoc (Y ⊗ₒ D) E H).trans (tAssoc ..)

def slideIso (D E H : N) : IsoA (D ⊗ₒ E ⊗ₒ H) (E ⊗ₒ D ⊗ₒ H) :=
  (tAssoc ..).symm.trans (((tBraid ..).tensor (IsoA.refl _)).trans (tAssoc ..))

variable {P Q H : N}

/-- Re-parenthesized output spectator for old trim. -/
def newOut (q : Mor Q (((Y ⊗ₒ D) ⊗ₒ E) ⊗ₒ H)) (v : Spigot Q) :
    Mor v.carrier (Y ⊗ₒ D ⊗ₒ E ⊗ₒ H ⊗ₒ v.carrier) :=
  turn (through (q ≫ₐ (reopen ..).hom) v.val)
    ((tAssoc D (E ⊗ₒ H) _).trans ((IsoA.refl _).tensor (tAssoc ..)))

def liftOut (a : Mor Q (((Y ⊗ₒ D) ⊗ₒ E) ⊗ₒ H)) (v : Spigot Q) :=
  turn (newOut a v) (slideIso ..)

lemma through_new (m : c.Meter) (y : Mor (Y ⊗ₒ D) (Y' ⊗ₒ D))
    {p : Mor P (Y' ⊗ₒ E)} {q : Mor Q (((Y ⊗ₒ D) ⊗ₒ E) ⊗ₒ H)} {g : Mor Q ((P ⊗ₒ D) ⊗ₒ H)}
    (k : c.Agree (q ≫ₐ (y ▷ₐ E) ▷ₐ H) (g ≫ₐ (p ▷ₐ D ≫ₐ (flip ..).hom) ▷ₐ H))
    (v : Spigot Q) :
    ∃ b, c.Agree (turn (feed y (newOut q v ≫ₐ (tAssoc ..).inv))
      (slideIso ..)) (feed p b) := by

  refine ⟨v.val ≫ₐ g ▷ₐ _ ≫ₐ (reopen ..).hom, ?_⟩
  have A : turn (feed y (newOut q v ≫ₐ (tAssoc ..).inv)) (slideIso ..) =
      liftOut (q ≫ₐ (y ▷ₐ E) ▷ₐ H) v := by
    dsimp only [liftOut,turn,feed,newOut,through,reopen,slideIso,IsoA.trans,IsoA.tensor,IsoA.symm,IsoA.refl]
    strings
  have B : feed p (v.val ≫ₐ g ▷ₐ _ ≫ₐ (reopen ..).hom) =
      liftOut (g ≫ₐ (p ▷ₐ D ≫ₐ (flip ..).hom) ▷ₐ H) v := by
    dsimp only [liftOut,turn,feed,newOut,through,reopen,slideIso,flip,IsoA.trans,IsoA.tensor,IsoA.symm,IsoA.refl]
    strings
  rw [A,B]
  unfold liftOut newOut turn through
  exact (((((k.seq_right m _).wr m _).seq_right m _).seq_left m _).seq_right m _).seq_right m _


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
