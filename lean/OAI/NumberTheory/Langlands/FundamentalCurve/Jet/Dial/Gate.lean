module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Irrationality transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

def Gate : Prop :=
  ∀ {R : Arith} [Ambient R] (C S : R.Bundle) (X : (C.tensor S).Cut) (h : ℝ) (U : S.Cut),
    C.Neutral → 0 < h →
    (∀ a, rk (X ⊓ (tLeft C.gen).sub a) ≤ h * rk a) →
    X ≤ (tLeft C.gen).sub U → rk X = h * rk U →
    S.d U = ⊥ → (C.tensor S).d X = ⊥

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
