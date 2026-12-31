module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cost
public import OAI.NumberTheory.Langlands.BiproConcrete
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Tightness test on a finite layer complex

An exactness cost test, purely in terms of charged mask kernels
on individual wires, and the arrows of a test. At each layer,
total incoming and outgoing differential ranks pay for the cost.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open scoped Ac

variable {S : Ac} [Abel S] [Measured S]
  {M : Type*} [GeneralizedBooleanAlgebra M]

/-- Cost condition, one object per layer. -/
def Funded (Ω : M) {V : ℕ → S}
    (K : ∀ k, M → Sb (V k)) (U : ∀ k, Sb (V k))
    (δ : ∀ k, Mor (V k) (V (k+1))) : Prop :=
  Saturates (fun k => maskCost Ω (K k) (U k))
    (fun k => maskCost Ω (K (k+1)) ((δ k).push (U k)))

/-- Cost condition, layers indexed by finite types `I k`. -/
def Tight (Ω : M) {I : ℕ → Type*} [∀ k, Finite (I k)]
    {X : ∀ k, I k → S}
    (K : ∀ k i, M → Sb (X k i)) (U : ∀ k i, Sb (X k i))
    (δ : ∀ k j i, Mor (X k i) (X (k+1) j)) : Prop :=
  Funded Ω
    (fun k a => Sb.prodPi fun i => K k i a)
    (fun k => Sb.prodPi (U k))
    (fun k => bipro.matrix (δ k))

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
