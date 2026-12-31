module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock

/-!
# Trace reach

Arithmetic property needed on a single Frobenius incidence edge.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge

open ArithmeticGeometry.Langlands

open NumberField

/-- A low and high label are linked by an algebraic trace of controlled
house (t clock tick, j shift). -/
def Reach (c : Challenge) (t j : ℕ) (low high : AbsGal c.P.F) : Prop :=
  ∃ z : 𝓞 c.P.E,
    (∀ σ : c.P.E →+* ℂ, ‖σ z‖ ≤
      (c.P.p : ℝ) ^ (t^70) * (c.P.Q : ℝ) ^ (c.P.α * j)) ∧
    ∀ s, Word.mk (c.height t s)
        ((c.P.sheet s).low low ⬝ᵥ (c.P.sheet s).Y high) =
      (c.P.sheet s).codec.red (c.height t s) z

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge
