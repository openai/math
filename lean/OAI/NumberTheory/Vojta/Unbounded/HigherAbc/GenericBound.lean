module

public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
public import OAI.NumberTheory.Vojta.Unbounded.ProjectiveRadical
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Theorem B: generic sequence interface

Asymptotic version used to extract an exceptional equation. In affine
coordinates normalized as in `NormalizedBound`.

The term log(m+1) will be an innocuous archimedean error in presenting
the height by maximum dlog wedges.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
open Filter MvPolynomial

@[expose] public def GenericBound : Prop :=
  ∀ {m : ℕ} {ι : Type} (u : Ultrafilter ι) (F E : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra (F i) (E i)]
    (a : ∀ i, Fin (m + 2) → E i),
    let H := fun i => tupleHeight (a i)
    (∃ b, ∀ i, Module.finrank (F i) (E i) ≤ b) →
    (∀ i, ∑ j, a i j = 0) →
    (∀ i j, a i j ≠ 0) →
    (∀ i, a i 0 = 1) →
    Tendsto H u atTop →
    NegligibleFieldCost u H F →
    (∀ Q : MvPolynomial (Fin m) ℚ, Q ≠ 0 →
      ∀ᶠ i in u, aeval (a i ∘ Fin.succ ∘ Fin.castSucc) Q ≠ 0) →
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in u, H i ≤ (radical (a i) + charge (F i) (E i)) +
        δ * H i + Real.log (m + 1)

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc
