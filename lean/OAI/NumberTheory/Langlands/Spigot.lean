module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Carried multipliers

For Paper 4 (§44: simultaneous choice, Hall).
In this version we drop the tensor-unit summand in each level of a peeling factor.
This allows combining the proofs of dominance and Hall.

## API

For `Y` in a symmetric additive tensor category:
* `Spigot Y`: a multiplier `carrier → Y ⊗ carrier`.
* `v.Hot`: the purely tensor-algebraic "generic" condition.
* `v.Rotor r`: hot with a carrier of rank one.
* `Spigot.Supply r`: a rotor exists for each `Y`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- A carried multiplier into `Y`. -/
structure Spigot {N : Ac} [Tensor N] (Y : N) where
  carrier : N
  val : Mor carrier (Y ⊗ₒ carrier)

namespace Spigot

variable {N : Ac} [Tensor N] {Y : N}

/-- A tower on a root multiplier. Index is the number of *non-root* levels.
Each level has the root action on the diagonal; off-diagonal, the level
just above feeds a factor of `Y`. Parameterized by the projection to the root. -/
inductive Tower (root : Spigot Y) :
    ℕ → (top : Spigot Y) → Mor top.carrier root.carrier → Prop where
  | leaf : Tower root 0 root (aid _)
  | fork {n : ℕ} {child top : Spigot Y} {π : Mor child.carrier root.carrier}
      {p : Mor top.carrier root.carrier} {q : Mor top.carrier (child.carrier ⊗ₒ Y)}
      (tower : Tower root n child π)
      (split : (bip.lift p q).IsIso)
      (left : top.val ≫ₐ Y ◁ₐ p =
        p ≫ₐ root.val + q ≫ₐ π ▷ₐ Y ≫ₐ (tBraid _ _).hom)
      (right : top.val ≫ₐ Y ◁ₐ q =
        q ≫ₐ child.val ▷ₐ Y ≫ₐ (tAssoc _ _ _).hom) :
      Tower root (n+1) top p

/-- Required height at the `i`th peeling step. -/
def height (i : ℕ) : ℕ := (Nat.unpair i).1 + 1

/-- Multiplier with arbitrarily many layers, peeled according to a fixed schedule. -/
def Hot (v : Spigot Y) : Prop :=
  ∃ u : ℕ → Spigot Y, u 0 = v ∧ ∀ i, ∃ p, Tower (u (i+1)) (height i) (u i) p

/-- Rotor: a hot multiplier on a carrier of rank one. -/
structure Rotor (v : Spigot Y) (r : N → ℝ) : Prop where
  hot : v.Hot
  rank : r v.carrier = 1

/-- Supply of rotors. -/
def Supply (r : N → ℝ) : Prop :=
  ∀ Y, ∃ v : Spigot Y, v.Rotor r

/-- A nonnegative invariant, additive on biproducts and multiplicative. -/
structure IsRank (r : N → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ r X
  iso : ∀ {X Y}, IsoA X Y → r X = r Y
  bip (X Y : N) : r (bip X Y) = r X + r Y
  tensor (X Y : N) : r (X ⊗ₒ Y) = r X * r Y

end Spigot
end OAI.NumberTheory.Langlands
