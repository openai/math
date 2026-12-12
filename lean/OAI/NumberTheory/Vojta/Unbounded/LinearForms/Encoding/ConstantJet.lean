module

public import OAI.NumberTheory.Vojta.Unbounded.FieldTerms
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- The integer `y` is encoded by an ordinary polynomial `f` over ℤ and a shift `a`
with `f(a+X) = y` modulo the ideal `(X)^s`. In `r` variables.
Total degree `≤ D` (not just separate degree bounds).
Shift and degree cost `≤ cost`, coefficient cost `≤ J + cost`
(log cost, computed via house and via coefficient sum norm respectively). -/
def Encoded (s r : ℕ) {L : Type} [Field L] [NumberField L] (y : 𝓞 L)
    (J cost : ℝ) : Prop :=
  ∃ D ≥ s, ∃ H : ℝ, 1 + D ≤ H ∧ D * H ≤ cost ∧
    ∃ f : MvPolynomial (Fin r) ℤ, f.totalDegree ≤ D ∧ ‖f‖ ≤ Real.exp (J + cost) ∧
      ∃ a : Fin r → L,
        (∀ i, ∃ b c : 𝓞 L, c ≠ 0 ∧ a i * (c : L) = b ∧
          ∀ v : InfinitePlace L, v (b : L) ≤ Real.exp H ∧ v (c : L) ≤ Real.exp H) ∧
        ∀ α : Fin r →₀ ℕ, α.degree < s →
          eval₂Hom (Int.castRingHom L) a (hasse α f) = if α = 0 then (y : L) else 0

/-- Prescribed constant jet (integral input, final cost). -/
def ConstantJetBound : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ u : ℝ, 0 < u →
    ∃ r : ℕ, 0 < r ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (L : Type) [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ), 0 ≤ J →
        (∀ v : InfinitePlace L, v (y : L) ≤ Real.exp J) →
        Encoded s r y J (C * cost u L)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
