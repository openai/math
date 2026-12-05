module

public import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace OAI

/-!
# Spanning by scalar-parameter fields

The path lift lemma uses bounded perturbations producing directions
`probe i t x` in the target space. We assume multiplying by smooth
scalars stays in the probe set, and finitely many probes times *Sobolev*
scalars generate the whole Banach space.
-/

public section

namespace Yamabe.Continuation.StratumInduction.Lifting

/-- A sufficient pointwise spanning condition for stable compact lifting.
`R` will consist of Sobolev coefficients, and `D` of smooth ones. -/
@[expose]
def HasScalarSpan {I X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set X) (probe : I → ℝ → X → Y) : Prop :=
  ∃ (R : Type) (_ : NormedAddCommGroup R) (_ : NormedSpace ℝ R)
      (_ : CompleteSpace R) (act : R →L[ℝ] Y →L[ℝ] Y) (D : Set R),
    Dense D ∧
    (∀ (i : I), ∀ r ∈ D, ∃ j, ∀ t, ∀ x ∈ U, probe j t x = act r (probe i t x)) ∧
    ∀ t, ∀ x ∈ U, ∃ (n : ℕ) (is : Fin n → I) (b : Fin n → (Y →L[ℝ] R)),
      ∀ y, (∑ j, act (b j y) (probe (is j) t x)) = y

end Yamabe.Continuation.StratumInduction.Lifting

end

end OAI
