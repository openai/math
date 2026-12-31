module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Swap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid

/-!
# Slot fusion system for P8 inverse transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
open scoped Ac
open ArithmeticIntersections Arith

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {t : Terrain} {L : ℝ}

/-- Morphism of tapes (only used for arrays). -/
structure Hom (A B : ETape P L) where
  tape (w) : Mor (A.T w).obj (B.T w).obj
  slot (X w) : Mor (A.S X w).obj (B.S X w).obj
  ev (X) {w} :
    0 ≤ w → slot X w ≫ₐ B.ev X w = A.ev X w ≫ₐ tape w
  radT (p) {u w} :
    0 ≤ u → u ≤ w → tape w ≫ₐ B.radT p u w = A.radT p u w ≫ₐ tape u
  radS (p X) {u w} :
    u ≤ w → slot X w ≫ₐ B.radS p X u w = A.radS p X u w ≫ₐ slot X u

/-- A simultaneous slot fusion system at fixed tapes' ground arithmetic
and bandwidth. -/
structure System (t : Terrain) (P : PrimePlaces R) (Q : PrimePlaces S) (L : ℝ) where
  m : Map R S
  N : ETape P L → S.Bundle
  swap {A B} : ETape.Valid A → ETape.Valid B →
    Swap Q m t (N A) (N B) A B

variable (s : System t P Q L)

structure System.Laws : Prop where
  strong : s.m.Strong
  places (p) : s.m.place (P.place p) = Q.place p
  neutral {A} : ETape.Valid A → (s.N A).Neutral
  rank {A} : ETape.Valid A → (s.N A).rank = A.mult
  forward {A B} (hA : ETape.Valid A) (hB : ETape.Valid B) :
    (s.swap hA hB).Laws
  backward {A B} (hA : ETape.Valid A) (hB : ETape.Valid B) :
    (s.swap hA hB).symm.Laws
  left {A A'} (hA : ETape.Valid A) (hA' : ETape.Valid A') (f : Hom A A') :
    ∃ g : Mor (s.N A).obj (s.N A').obj,
      ∀ {B} (hB : ETape.Valid B) (X),
        (s.swap hA hB X).hom ≫ₐ g ▷ₐ s.m.c (B.S X 0).obj =
          (s.N B).obj ◁ₐ s.m.c.map (f.slot X 0) ≫ₐ (s.swap hA' hB X).hom
  right {B B'} (hB : ETape.Valid B) (hB' : ETape.Valid B') (f : Hom B B') :
    ∃ g : Mor (s.N B).obj (s.N B').obj,
      ∀ {A} (hA : ETape.Valid A) (X),
        (s.swap hA hB X).hom ≫ₐ (s.N A).obj ◁ₐ s.m.c.map (f.slot X 0) =
          g ▷ₐ s.m.c (A.S X 0).obj ≫ₐ (s.swap hA hB' X).hom

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
