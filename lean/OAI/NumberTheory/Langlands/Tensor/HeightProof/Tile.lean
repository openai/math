module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Defs

/-! A profitable tile with two-piece decompositions. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

variable {X K : Type} [Field K] [NumberField K]

structure Tile (S : Stage K) (H : Price X K) where
  sites : Finset X
  inhabited : sites.Nonempty
  rows : Type
  [finite : Finite rows]
  A : Format X rows
  supported : A.On sites
  t : rows → K
  ne : t ≠ 0
  h : ℝ
  price : H.eval A t = h
  l : ℝ
  pos : 0 < l
  small : l ≤ 1
  u : Side → Bool → rows → K
  a : Side → Bool → ℝ
  eqn : ∀ s, t = ∑ j, u s j
  cost : ∀ s j, Cost S s (u s j) (a s j)
  profit : ∀ s j, H.eval A (u s j) ≤
    ↑(h - 100 - H.width .trivial sites - l * a s j)

attribute [instance] Tile.finite

end OAI.NumberTheory.Langlands.Tensor.HeightProof
