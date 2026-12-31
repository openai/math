module

public import OAI.NumberTheory.Langlands.Tensor.Law

/-!
# Convexity in the placements

See Paper I, `tensor:reduction`, and Paper VII, `Wv:windows:lem:A-convex`,
`Wv:price:placement`.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- API assumption for placement convexity; `placementAPI` in
`PlacementClosure` closes it. Only the individual leg distance
equalities are needed: no ambient geodesic space.

Used for trivial and nonarchimedean tariffs (`side = 0`). -/
class PlacementAPI : Prop where
  eval_convex : ∀ {X K} [Field K] {p : Price X K} {τ}, p.Law τ → τ.side = 0 →
    ∀ {Y α} [Finite α] (A : Format Y α) (t : α → K) (x y z : Y → X)
      {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (∀ i, p.gap τ (x i) (z i) = b * p.gap τ (x i) (y i)) →
      (∀ i, p.gap τ (z i) (y i) = a * p.gap τ (x i) (y i)) →
      p.eval (A.map z) t ≤ ↑a * p.eval (A.map x) t + ↑b * p.eval (A.map y) t

namespace Price.Law

alias eval_convex := PlacementAPI.eval_convex

end Price.Law
end OAI.NumberTheory.Langlands.Tensor
