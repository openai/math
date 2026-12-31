module

public import OAI.NumberTheory.Langlands.StrongAPI
public import OAI.NumberTheory.Langlands.RS.PairAPI

/-!
# Rankin–Selberg: explicit product formulas

Spells out `pu:completion` in addition to `pu:poles`. The shifts are the
flattened multiset over archimedean places. See `RSCompletion` for the
pair data (including conductor) and `FiniteRS.PairDefs` for the epsilon
normalization via the local gamma factor.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F]

/-- The centered completion has the convergent product formula
in the right half-plane `1 < re s`. -/
structure EulerData.ProductLaw (D : EulerData F) : Prop where
  finite (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => ((D.roots v).map fun a => 1 - a * (v.q : ℂ) ^ (-s)).prod⁻¹) (D.L s)
  completed (s : ℂ) (hs : 1 < s.re) :
    D.completedCentered s =
      (D.conductor : ℂ) ^ ((s - 1/2)/2) *
        (D.shifts.map fun μ => Complex.Gammaℝ (s + μ)).prod * D.L s
  ne_zero (s : ℂ) (hs : 1 < s.re) : D.completedCentered s ≠ 0

namespace RS

structure ProductLaw {n m : ℕ} (π : UCusp F n) (τ : UCusp F m) : Prop where
  pair : PairLaw π.loc τ.loc
  completion : (π.pair τ).ProductLaw
  epsilon (s : ℂ) :
    (∏ᶠ v, pairEpsilon (π.loc v) (τ.loc v) s) =
      (π.pairRootNumber τ : ℂ) * ((π.pair τ).conductor : ℂ) ^ (-(s - 1/2))
  conductor (v : FinPlace F) (ψ : AddCharacter (Place.finite v).Comp)
    (hψ : ψ ≠ 1) (h : ψ.conductor = 0) :
    let ε := FiniteRS.pairEpsilon ψ (π.loc (.finite v)).toIrr (τ.loc (.finite v)).toIrr
    ε (1/2) ≠ 0 ∧ ∀ s,
      ε s = ε (1/2) * (v.q : ℂ) ^ (-(π.loc.pairConductor τ.loc v : ℂ) * (s - 1/2))

/-- Rankin–Selberg theorem together with the product normalizations. -/
structure ProductTheorem (F : Type) [Field F] [NumberField F] : Prop where
  main : Theorem F
  product {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    ProductLaw π τ
  std (v : Place F) : stdCharacter v.Comp ≠ 1
  exists_zero_conductor (v : FinPlace F) :
    ∃ ψ : AddCharacter (Place.finite v).Comp, ψ ≠ 1 ∧ ψ.conductor = 0
  generic {n : ℕ} [NeZero n] (π : UCusp F n) (v : FinPlace F) :
    (π.loc (.finite v)).toIrr.Generic

end RS
end OAI.NumberTheory.Langlands
