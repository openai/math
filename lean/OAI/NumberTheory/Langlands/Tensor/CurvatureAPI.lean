module

public import OAI.NumberTheory.Langlands.Tensor.Law

/-!
# Curvature

CAT(0) inequality for any triangle in placements of a tensor price
(nonarchimedean or trivial), given also a placement on one side.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

class CurvatureAPI : Prop where
  gap_sq : ∀ {X K} [Field K] {p : Price X K} {τ},
    p.Law τ → τ.side = 0 → ∀ {x y z : X} {a b : ℝ},
    0 ≤ a → 0 ≤ b → a + b = 1 →
    p.gap τ x z = b * p.gap τ x y →
    p.gap τ z y = a * p.gap τ x y →
    ∀ w : X,
    p.gap τ z w ^ 2 ≤
      a * p.gap τ x w ^ 2 + b * p.gap τ y w ^ 2 - a * b * p.gap τ x y ^ 2

alias Price.Law.gap_sq := CurvatureAPI.gap_sq

end OAI.NumberTheory.Langlands.Tensor
