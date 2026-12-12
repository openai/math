module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Disc
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Kaehler.Basic

/-! # p-adic Schanuel

Statement from PadicSchanuel, thm:main. -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PadicComplex NormedSpace KaehlerDifferential

/-- Rational rank of a finite tuple. -/
noncomputable def rationalRank {ι K : Type*} [Field K] [CharZero K] (z : ι → K) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- `ω(z)`, discrepancy of the universal derivation. -/
noncomputable def discrepancy {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (z : K) : Ω[K⁄ℚ] :=
  (exp z)⁻¹ • D ℚ K (exp z) - D ℚ K z

/-- p-adic Schanuel: transcendence degree bound and differential rank identity.
Includes convergence and nonvanishing on the exponential disk.

`expRadius p` is `p^(-1/(p-1))`. -/
def Conjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]), (∀ i, ‖z i‖ < expRadius p) →
    (∀ i, HasSum (fun j : ℕ => (z i)^j / (j.factorial : ℂ_[p])) (exp (z i)) ∧ exp (z i) ≠ 0) ∧
    (rationalRank z : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))) ∧
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range (discrepancy ∘ z))) = rationalRank z

end OAI.NumberTheory.Transcendence.PadicSchanuel
