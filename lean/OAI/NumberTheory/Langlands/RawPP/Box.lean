module

public import OAI.NumberTheory.Langlands.RawPP.PPOps

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{u}}

namespace RawPP

variable {X Y : C}

/-- A subquotient on one wire, specified as a pair of nested predicates. -/
structure Box (S : RawPP C) (X : C) where
  lo : S.pred X
  hi : S.pred X
  le : lo ≤ hi

/-- Whole box. -/
def whole (S : RawPP C) (X : C) : S.Box X := ⟨⊥, ⊤, bot_le⟩

/-- A subquotient, including its ambient wire. -/
structure Interval (S : RawPP C) where
  wire : C
  box : S.Box wire

/-- That a predicate on two wires represents a graph of a morphism of boxes. We always
use the full preimage on the upper endpoints. -/
structure Maps (S : RawPP C) (A : S.Box X) (B : S.Box Y) (R : S.pred (bip X Y)) : Prop where
  dom : S.dom R = A.hi
  ran : S.ran R ≤ B.hi
  ker : A.lo ≤ S.ker R
  mulVal : S.mulVal R = B.lo

/-- Zero graph. -/
def zeroGraph (S : RawPP C) (A : S.Box X) (B : S.Box Y) : S.pred (bip X Y) :=
  S.prod A.hi B.lo

/-- Lifted graph of a base arrow inducing a map of subquotients. -/
def descGraph (S : RawPP C) (f : Mor X Y) (A : S.Box X) (B : S.Box Y) :
    S.pred (bip X Y) :=
  S.pre bip.fst A.hi ⊓ S.pre (bip.fst ≫ₐ f - bip.snd) B.lo

/-- Identity graph. -/
def idGraph (S : RawPP C) (A : S.Box X) : S.pred (bip X X) :=
  S.descGraph (aid X) A A

/-- Fiberwise sum of two relations. -/
def addGraph (S : RawPP C) (R T : S.pred (bip X Y)) : S.pred (bip X Y) :=
  let f : Mor (bip (bip X Y) Y) (bip X Y) :=
    bip.lift (bip.fst ≫ₐ bip.fst) ((bip.fst ≫ₐ bip.snd) + bip.snd)
  S.map f (S.pre bip.fst R ⊓ S.pre (bip.lift (bip.fst ≫ₐ bip.fst) bip.snd) T)

/-- Fiberwise negative. -/
def negGraph (S : RawPP C) (R : S.pred (bip X Y)) : S.pred (bip X Y) :=
  S.pre (bip.lift bip.fst (-bip.snd)) R

/-- A bundled morphism of boxes. -/
structure Graph (S : RawPP C) (A : S.Box X) (B : S.Box Y) where
  rel : S.pred (bip X Y)
  maps : S.Maps A B rel

end RawPP
end OAI.NumberTheory.Langlands
