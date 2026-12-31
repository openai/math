module

public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Geo
public import OAI.NumberTheory.Langlands.Tensor.Penalty.API
public import OAI.NumberTheory.Langlands.Tensor.Pressure.Basic
public import OAI.NumberTheory.Langlands.Tensor.Price.Eval

/-!
# Scalar pressure gain from amplified homogeneous sectors

Combined penalty estimate for Papers I and VII, allowing nonarchimedean
tariff.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify

open Finset Filter Topology

/-- Price of the scalar multiplication sheet, with constant per-particle
fees `A` at the root and `b i` on input leg i. -/
def cost {X K I : Type} [Field K] [Fintype I] (p : Price X K)
    (x : X) (y : I → X) (A : ℝ) (b : I → ℝ) : EReal :=
  p.cost (Pressure.sheet x y (fun k => A*k) (fun i k => b i*k))

/-- At an interior fee vector, an estimate from below on slopes in the
positive orthant is simultaneously realized by a density `d`. Any additional
bonuses on leg exponents increase price by at least the sum of geometric
expectations at those densities, less tariff error. -/
class API : Prop where
  amplify : ∀ {X K I : Type} [Field K] [Fintype I]
    {p : Price X K} {τ : Tariff K} {C : ℝ}
    {x : X} {y : I → X} {A : ℝ} {b : I → ℝ} {P : ℝ} {L : I → ℝ},
    p.Law τ → Loss τ C → cost p x y A b = P →
    (∀ᶠ v in 𝓝 (0 : I → ℝ), 0 ≤ v →
      ↑(P + ∑ i, L i * v i) ≤ cost p x y A (b+v)) →
    (∃ ε : ℝ, 0 < ε ∧ cost p x y A (fun i => b i + ε) < ⊤) →
    ∃ d : I → ℝ, 0 ≤ d ∧ L ≤ d ∧
      (∀ v : I → ℝ, ↑(P + ∑ i, d i * v i) ≤ cost p x y A (b+v)) ∧
      ∀ f : I → ℕ → ℝ, (∀ i, Slow (f i)) →
        ↑(P + ∑ i, (geo (d i) (f i) - C * Real.sqrt (d i))) ≤
          p.cost (Pressure.sheet x y (fun k => A*k) (fun i k => b i*k + f i k))

end OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify
