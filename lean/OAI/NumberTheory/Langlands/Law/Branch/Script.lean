module

public import OAI.NumberTheory.Langlands.Feed
public import Mathlib.Data.Finset.NoncommProd

/-!
# Letter families at commuting positions

Each position supports a finite alphabet of operators. Products, one
letter per position, give a feed for evaluating flags.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Branch

open scoped Ac
open Finset

variable {A : Ac} {X Y : A}
  {α Z : Type*} {ε : α}

structure Script (Z : Type*) (ε : α) (X : A) where
  letter : Z → α → Mor X X
  one : ∀ z, letter z ε = aid X
  comm : ∀ {z z' : Z}, z ≠ z' → ∀ a b,
    letter z a ≫ₐ letter z' b = letter z' b ≫ₐ letter z a

namespace Script

variable (s : Script Z ε X)

def spell (d : Finset Z) (w : Z → α) : Mor X X :=
  d.noncommProd (fun z => s.letter z (w z)) (fun _ _ _ _ h => (s.comm h ..).symm)

theorem spell_insert [DecidableEq Z] {d : Finset Z} {z} (hz : z ∉ d) (w) :
    s.spell (insert z d) w = s.spell d w ≫ₐ s.letter z (w z) :=
  noncommProd_insert_of_notMem _ _ _ _ hz

theorem spell_insert' [DecidableEq Z] {d : Finset Z} {z} (hz : z ∉ d) (w) :
    s.spell (insert z d) w = s.letter z (w z) ≫ₐ s.spell d w :=
  noncommProd_insert_of_notMem' _ _ _ _ hz

@[simp] theorem spell_empty (w) : s.spell ∅ w = aid X := rfl

theorem spell_induction {d : Finset Z} {w} (P : Mor X X → Prop)
    (one : P (aid X)) (seq : ∀ f g, P f → P g → P (f ≫ₐ g))
    (h : ∀ z ∈ d, P (s.letter z (w z))) : P (s.spell d w) :=
  noncommProd_induction _ _ _ _ (fun f g h k => seq g f k h) one h

@[simp] theorem spell_one (d : Finset Z) : s.spell d (fun _ => ε) = aid X :=
  spell_induction s (· = aid X) rfl (by rintro _ _ rfl rfl; simp) (fun _ _ => s.one _)

variable [Fintype Z]

def feed : Feed (Z → α) X :=
  ⟨s.spell univ, _, s.spell_one _⟩

section
variable [DecidableEq Z]

theorem extract (w) (z) :
    s.feed.act w = s.spell (univ.erase z) w ≫ₐ s.letter z (w z) := by
  rw [← s.spell_insert (notMem_erase _ _), insert_erase (mem_univ _)]
  rfl

theorem extract' (w) (z) :
    s.feed.act w = s.letter z (w z) ≫ₐ s.spell (univ.erase z) w := by
  rw [← s.spell_insert' (notMem_erase _ _), insert_erase (mem_univ _)]
  rfl

omit [Fintype Z] in
theorem spell_update {d : Finset Z} {z} (hz : z ∉ d) (w a) :
    s.spell d (Function.update w z a) = s.spell d w :=
  noncommProd_congr rfl (fun i hi => by simp [show i ≠ z from ne_of_mem_of_not_mem hi hz]) _

def blank (z : Z) : Feed (Z → α) X :=
  ⟨s.spell (univ.erase z), _, s.spell_one _⟩

theorem update_unit (w) (z) :
    s.feed.act (Function.update w z ε) = (s.blank z).act w := by
  rw [s.extract _ z, s.spell_update (notMem_erase _ _), Function.update_self,
    s.one, Mor.seq_aid]
  rfl

theorem action (w) (z) (g : Mor X X) (f : α → Option α)
    (m : ∀ a, s.letter z a ≫ₐ g = (f a).elim 0 (s.letter z)) :
    s.feed.act w ≫ₐ g = ((f (w z)).map (Function.update w z)).elim 0 s.feed.act := by
  rw [s.extract w z, Mor.seq_assoc, m]
  cases f (w z) with
  | none => simp
  | some _ =>
    simp only [Option.elim_some, Option.map_some]
    rw [s.extract _ z, s.spell_update (notMem_erase _ _), Function.update_self]

end

def turn (u : Equiv.Perm Z) : Script Z ε X where
  letter z := s.letter (u z)
  one _ := s.one _
  comm h := s.comm (u.injective.ne h)

theorem feed_turn (u : Equiv.Perm Z) (w) :
    s.feed.act w = (s.turn u).feed.act (w ∘ u) := by
  classical
  have aux (d : Finset Z) :
      s.spell (d.map u.toEmbedding) w = (s.turn u).spell d (w ∘ u) := by
    induction d using Finset.induction with
    | empty => simp
    | insert z d hz ih =>
      rw [map_insert, s.spell_insert (by simpa), ih, spell_insert _ hz]
      rfl
  simpa [feed] using aux univ

omit [Fintype Z] in
theorem spell_insert_port [Tensor A]
    (t : Script Z ε Y) (p : Port X Y) (d : Finset Z) (w)
    (h : ∀ z ∈ d, t.letter z (w z) = p.insert (s.letter z (w z))) :
    t.spell d w = p.insert (s.spell d w) := by
  unfold spell
  erw [map_noncommProd]
  exact noncommProd_congr rfl h _

theorem feed_turn_iso [Tensor A] (u : Equiv.Perm Z) (e : IsoA X X)
    (h : ∀ z a, (Port.ofIso e).insert (s.letter z a) = s.letter (u z) a) (w) :
    s.feed.act w ≫ₐ e.hom = e.hom ≫ₐ s.feed.act (w ∘ u.symm) := by
  rw [s.feed_turn u (w ∘ _), show (w ∘ u.symm) ∘ u = w by ext; simp]
  simp only [feed]
  rw [s.spell_insert_port (s.turn u) (Port.ofIso e) _ _ (fun z _ => (h z _).symm),
    Port.insert_ofIso]
  simp

end Script
end OAI.NumberTheory.Langlands.Law.Branch

