module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wander.SquareCost

/-! # EC input to wandering construction -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wander

open ArithmeticIntersections Arith Filter Topology

/-- Suppose paying at least a fixed amount on the square and
asymptotically transverse to countably many tests. Then can still
pay that amount attaining exact transversality. -/
def Spark (R : Arith) : Prop :=
  ∀ (A : R.Bundle), A.Neutral →
    ∀ {p : A.Cut} {δ}, A.Rational p →
      ∀ (f : ℕ → A.Cut), (∀ n, A.Clear (f n)) → (∀ n, δ ≤ cost A p (f n)) →
        ∀ {ι : Type} [Countable ι] (z : ι → A.Cut),
          (∀ i, Tendsto (fun n => rk (z i ⊔ f n)) atTop (𝓝 A.rank)) →
          ∃ q, A.Clear q ∧ δ ≤ cost A p q ∧ ∀ i, z i ⊔ q = ⊤

end OAI.NumberTheory.Langlands.FundamentalCurve.Wander
