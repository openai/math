module

public import OAI.NumberTheory.Langlands.Tile.Cross
public import OAI.NumberTheory.Langlands.PagesProd

/-!
# Low-high tile expansion on two registers

Interface like `Tile.Cross`, but here comparing the negative test on
one register with the positive test on another copy, where the registers
are related by a controlled scalar block with respect to the complementary
registers. (Applications include a shear.)

Here the second register is presented via a relabeling
`e : W × V ≃ W × V`; the second register values are read on the first
component after applying e. Only this component is constrained.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tile

open Combinatorics.Langlands LinearAlgebra.Langlands

universe u

def Twin (C : ℝ) : Prop :=
  ∀ {R P S P' S' ι κ V : Type} [CommRing R] [CommRing P] [CommRing S]
    [CommRing P'] [CommRing S'] [AddCommGroup V]
    [Finite R] [Finite P] [Finite S] [Finite P'] [Finite S'] [Finite V]
    [Fintype ι] [Finite κ]
    {X : Type u} [MetricSpace X] [Zero X] [CAT0Cone X]
    (B : Book ((κ → ι → R) × V) X)
    (low : Tile R P S) (high : Tile R P' S')
    (e : (κ → ι → R) × V ≃ (κ → ι → R) × V)
    (a : R)
    {c r : ι → R},
    B.Sparse → (∀ p q, (e (p+q)).1 = (e p).1 + (e q).1) →
    (∀ w, (e (w,0)).1 = a • w) →
    PrimitiveVec (low.top ∘ c) → PrimitiveVec r →
    let k : ℝ := Nat.card κ
    let d := digitLoss ((κ → ι → R) × V) + k * (low.loss + high.loss)
    |pairing (B.left (low.erase κ c).negPoint)
        ((B.relabel e).left (high.peek κ r).point) +
      B.rate * k * (low.gain high (a * (r ⬝ᵥ c)))| ≤
      C * B.rate * (d + Real.sqrt (d * (k * Real.log (Nat.card P))))

end OAI.NumberTheory.Langlands.Tile
