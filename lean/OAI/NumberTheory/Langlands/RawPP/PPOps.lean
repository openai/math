module

public import OAI.NumberTheory.Langlands.PPDefs

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{u}}

/-! Common linear operations and calculus of relations, definition layer.

The convention for a relation from `X` to `Y` is a predicate on `bip X Y`.
-/

namespace RawPP

variable (S : RawPP C) {X Y Z : C}

/-- Direct sum of two predicates. -/
def prod (p : S.pred X) (q : S.pred Y) : S.pred (bip X Y) :=
  S.pre bip.fst p ⊓ S.pre bip.snd q

/-- The graph of a wire morphism. -/
def graph (f : Mor X Y) : S.pred (bip X Y) :=
  S.map (bip.lift (aid X) f) ⊤

/-- Relational composition (first R then T). -/
def seq (R : S.pred (bip X Y)) (T : S.pred (bip Y Z)) : S.pred (bip X Z) :=
  let f : Mor (bip (bip X Y) Z) (bip X Z) :=
    bip.lift (bip.fst ≫ₐ bip.fst) bip.snd
  S.map f (S.pre bip.fst R ⊓ S.pre (bip.lift (bip.fst ≫ₐ bip.snd) bip.snd) T)

/-- Converse relation. -/
def rev (R : S.pred (bip X Y)) : S.pred (bip Y X) :=
  S.pre (bip.lift bip.snd bip.fst) R

/-- Relational image. -/
def image (R : S.pred (bip X Y)) (p : S.pred X) : S.pred Y :=
  S.map bip.snd (R ⊓ S.pre bip.fst p)

/-- Domain. -/
def dom (R : S.pred (bip X Y)) : S.pred X := S.map bip.fst R

/-- Range. -/
def ran (R : S.pred (bip X Y)) : S.pred Y := S.map bip.snd R

/-- Inputs relating to zero. -/
def ker (R : S.pred (bip X Y)) : S.pred X := S.pre bip.inl R

/-- Outputs in relation with zero. -/
def mulVal (R : S.pred (bip X Y)) : S.pred Y := S.pre bip.inr R

end RawPP

end OAI.NumberTheory.Langlands
