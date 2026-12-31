module

public import OAI.NumberTheory.Langlands.RawPP.PPOps

/-!
Further linear relation operations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP

open scoped Ac

variable {C : Ac} (S : RawPP C) {X Y : C}

/-- Graph of a total single-valued function. -/
def IsFn (R : S.pred (bip X Y)) : Prop :=
  S.dom R = ⊤ ∧ S.mulVal R = ⊥

/-- Vertical thickening. -/
def fat (R : S.pred (bip X Y)) (p : S.pred Y) : S.pred (bip X Y) :=
  R ⊔ S.map bip.inr p

/-- Relation of tuples from feeding an expression into another relation on an unrelated sort:
`{((x,y),z) | (x,y) ∈ R ∧ (f(x,y), z) ∈ T}`. -/
def feed {V W : C} (R : S.pred (bip X Y)) (f : Mor (bip X Y) V) (T : S.pred (bip V W)) :
    S.pred (bip (bip X Y) W) :=
  S.pre bip.fst R ⊓ S.pre (bip.lift (bip.fst ≫ₐ f) bip.snd) T

/-- Pointwise sum of relations. -/
def plus (R T : S.pred (bip X Y)) : S.pred (bip X Y) :=
  let g : Mor (bip (bip X Y) Y) (bip X Y) :=
    bip.lift (bip.fst ≫ₐ bip.fst) ((bip.fst ≫ₐ bip.snd) + bip.snd)
  S.map g (S.feed R bip.fst T)

end OAI.NumberTheory.Langlands.RawPP
