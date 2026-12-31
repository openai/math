module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Rectangular approximations

P4 `pair:rectangular`. We use expressions on tensor product wires generated
from bottom and top by lattice operations and projections and preimages along
product maps. These expressions do not require a bound on the number of operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac} [Tensor S] [Abel S]

/-- Rectangular cut. -/
inductive Rect : {X Y : S} → Sb (X ⊗ₒ Y) → Prop
  | bot {X Y : S} : Rect (⊥ : Sb (X ⊗ₒ Y))
  | top {X Y : S} : Rect (⊤ : Sb (X ⊗ₒ Y))
  | inf {X Y : S} {U V : Sb (X ⊗ₒ Y)} : Rect U → Rect V → Rect (U ⊓ V)
  | sup {X Y : S} {U V : Sb (X ⊗ₒ Y)} : Rect U → Rect V → Rect (U ⊔ V)
  | pull {X Y X' Y' : S} (f : Mor X X') (g : Mor Y Y') {U} :
      Rect U → Rect ((f ⊗ₐ g).pull U)
  | push {X Y X' Y' : S} (f : Mor X X') (g : Mor Y Y') {U} :
      Rect U → Rect ((f ⊗ₐ g).push U)

variable {X Y : S}

/-- Amplify on left. -/
def padL (A : S) (U : Sb (X ⊗ₒ Y)) : Sb ((A ⊗ₒ X) ⊗ₒ Y) :=
  (tAssoc _ _ _).hom.pull ((tLeft A).sub U)

/-- Amplify on right. -/
def padR (B : S) (U : Sb (X ⊗ₒ Y)) : Sb (X ⊗ₒ Y ⊗ₒ B) :=
  (tAssoc _ _ _).hom.push ((tRight B).sub U)

/-- Rectangular approximation to error `e` (or any slightly larger error) after
separate amplification. -/
def RectApprox [Measured S] (U : Sb (X ⊗ₒ Y)) (e : ℝ) : Prop :=
  ∀ d > e, ∃ A B : S, len S A = 1 ∧ len S B = 1 ∧
    ∃ V, Rect V ∧ (len S).sbDist (padR B (padL A U)) V ≤ d

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
