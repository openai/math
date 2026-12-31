module

public import OAI.NumberTheory.Langlands.Tile.Patch
public import OAI.NumberTheory.Langlands.Tile.Peek
public import OAI.NumberTheory.Langlands.Tile.Erase

/-!
# Low-high tile expansion

Interface to the tile expansion theorem, for example in Paper 7 LT:height.
Controlling the cross product of the low and high test points in
a sparse book. The error only involves square root of the scale of
the low point (not the possibly enormous suffix).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tile

open Combinatorics.Langlands LinearAlgebra.Langlands

universe u

def Cross (C : ℝ) : Prop :=
  ∀ {R P S P' S' ι κ : Type} [CommRing R] [CommRing P] [CommRing S]
    [CommRing P'] [CommRing S']
    [Finite R] [Finite P] [Finite S] [Finite P'] [Finite S']
    [Fintype ι] [Finite κ]
    {X : Type u} [MetricSpace X] [Zero X] [CAT0Cone X]
    (B : Book (κ → ι → R) X) (low : Tile R P S) (high : Tile R P' S')
    {c r : ι → R},
    B.Sparse → PrimitiveVec (low.top ∘ c) → PrimitiveVec r →
    let k : ℝ := Nat.card κ
    let d := digitLoss (κ → ι → R) + k * (low.loss + high.loss)
    |pairing (B (low.erase κ c).negPoint) (B (high.peek κ r).point) +
      B.rate * k * (low.gain high (r ⬝ᵥ c))| ≤
      C * B.rate * (d + Real.sqrt (d * (k * Real.log (Nat.card P))))

end OAI.NumberTheory.Langlands.Tile
