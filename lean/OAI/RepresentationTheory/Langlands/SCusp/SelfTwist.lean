module

public import OAI.NumberTheory.Langlands.FiniteRS.Gamma
public import OAI.NumberTheory.Langlands.MerUnits.Exponent
public import OAI.NumberTheory.Langlands.BZ.Char
public import OAI.NumberTheory.Langlands.LocalChar.Unramified

/-!
# Unramified self-twist lemma (Paper 6 loc:selftwist)
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Degree of the standard gamma monomial in `q^(-s)`, i.e., conductor exponent
for a supercuspidal of rank greater than one with respect to `ψ` (not necessarily
normalized to have conductor the integer ring). -/
def conductor (ψ : AddCharacter K) (σ : UPCusp K) : ℤ :=
  (FiniteRS.pairGamma ψ σ.toIrr (UPCusp.triv K).toIrr).monDegree (resCard K)

class SelfTwist : Prop where
  self_twist {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (σ : UPCusp K) (hr : 1 < σ.rank)
    (hd : (σ.rank : ℤ) ∣ conductor ψ σ)
    (hmin : ∀ χ : LocalChar K, χ.IsUnitary → conductor ψ σ ≤ conductor ψ (σ.twist χ)) :
    ∃ χ : LocalChar K, χ.IsUnitary ∧ χ.Unramified ∧ χ ≠ 1 ∧ σ.twist χ = σ

end OAI.RepresentationTheory.Langlands.SCusp
