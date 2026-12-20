module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Completion

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL

open Classic

/-- Every rational elliptic curve admits a weight-two cusp form on some
Γ₀(N), with q-expansion matching its full Euler product at *all* primes
and with a Fricke sign, plus some control of level (see
`Classic.Atlas.StrongAt`). No claim here of conductor formula, modular
parametrization, etc.
-/
def Modularity : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ A : Atlas, A.Strong ∧ ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q

theorem Modularity.completion (h : Modularity) : CompletionExistence := by
  intro E hE
  obtain ⟨A, hA, hpoly⟩ := h E hE
  exact hA.complete E hpoly

end OAI.NumberTheory.RankCircuits.XL
