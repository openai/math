module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Separation
public import OAI.NumberTheory.Langlands.ED.Row
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank bound from filtrations

Numerical criterion. Used in the alignment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι]

def bothRow {α} (u v : ι → α) : ι × Fin 2 → α :=
  fun i => if i.2 = 0 then u i.1 else v i.1

/-- Price per grade. -/
def cost (β : ℝ) (x y b : Width (ι × Fin 2) →ₗ[ℚ] ℝ) (W : Width (ι × Fin 2)) : ℝ :=
  x W * y W - β * (b W)^2

/-- The scores encode a common Hermitian gram. -/
structure Scores (x y b : Width (ι × Fin 2) →ₗ[ℚ] ℝ)
    (G : Matrix ι ι ℂ) : Prop where
  psd : G.PosSemidef
  val : ∀ u v : ι → GaussRat,
    let w := Width.sq (bothRow u v)
    let u' := GaussRat.toComplex ∘ u
    let v' := GaussRat.toComplex ∘ v
    x w = (star u' ⬝ᵥ G *ᵥ u').re ∧
    y w = (star v' ⬝ᵥ G *ᵥ v').re ∧
    b w = (star u' ⬝ᵥ G *ᵥ v').re

/-- Moves: forward is a pencil sequence. Reverse is the opposite filtration
with pure-direction catalysts to efface the extension class. -/
structure Moves (M : Market (Width (ι × Fin 2))) : Prop where
  start : M.run [[0]]
  forward : ∀ W v,
    let V := W + twice v
    M.Move [V, V] [V + twice v, W]
  reverse : ∀ W u v, ∃ k : ℕ,
    let V := W + twice (bothRow u v)
    let p := k • twice (bothRow u 0)
    let q := k • twice (bothRow 0 v)
    let T := W + p + q
    M.Move [V + twice (bothRow u v), T, T, T, T]
      [T + q, T + q, W + p + p, V, V]

class NumericAPI : Prop where
  rank_le {ι : Type} [Fintype ι]
      {x y b : Width (ι × Fin 2) →ₗ[ℚ] ℝ} {G : Matrix ι ι ℂ} {β : ℝ}
      (M : Market (Width (ι × Fin 2))) :
    Moves M → Scores x y b G → M.Sound (cost β x y b) → G.rank * β ≤ 2

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
