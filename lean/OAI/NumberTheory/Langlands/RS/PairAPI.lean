module

public import OAI.NumberTheory.Langlands.RSCompletion
public import OAI.NumberTheory.Langlands.RSGeneric
public import OAI.NumberTheory.Langlands.Tempered
public import OAI.NumberTheory.Langlands.EulerData.LocalFactor
public import OAI.NumberTheory.Langlands.AutoFamily.FamilyBasic
public import OAI.NumberTheory.Langlands.SatakeDefs
public import OAI.NumberTheory.Langlands.RS.Gamma
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs

/-! Local factor identities and epsilon product. -/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.RS

open Extensions

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
  (π : AutoFamily F n) (τ : AutoFamily F m)

/-- Properties of the local factors, for a pair of everywhere-tempered
families of local representations, almost everywhere spherical. -/
structure PairLaw : Prop where
  dual : π.dual.pair τ.dual = (π.pair τ).bar
  tempered : (π.pair τ).Tempered
  roots (v : FinPlace F)
    (hp : (π (.finite v)).Spherical) (ht : (τ (.finite v)).Spherical) :
    (π.pair τ).roots v = (π (.finite v)).satake.tensor (τ (.finite v)).satake
  gamma (v) : pairGamma (π v) (τ v) =
    pairEpsilon (π v) (τ v) * ((π.pair τ).bar.localFactor v).reflect 1 / (π.pair τ).localFactor v
  norm (v) : ∃ C : ℝ, 0 < C ∧ ∀ s,
    ‖pairEpsilon (π v) (τ v) s‖ = C ^ ((1 : ℝ) / 2 - s.re)
  half (v) : pairEpsilon (π v) (τ v) (1/2) = pairEpsilonHalf (π v) (τ v)
  cofinite : ∀ᶠ v in cofinite, pairEpsilon (π v) (τ v) = 1
  total (s) : (∏ᶠ v, ‖pairEpsilon (π v) (τ v) s‖) = (π.pair τ).conductor ^ ((1 : ℝ) / 2 - s.re)
  norm_rootNumber : ‖(π.pairRootNumber τ : ℂ)‖ = 1
  product : (∏ᶠ v, pairEpsilon (π v) (τ v)) =
    MerUnits.const (π.pairRootNumber τ) *
    ((π.pair τ).conductorFactor.reflect 1 / (π.pair τ).conductorFactor)
  cofinite_conductor : ∀ᶠ v in Filter.cofinite, π.pairConductor τ v = 0

class PairTheory (F : Type) [Field F] [NumberField F] : Prop where
  law {n m : ℕ} [NeZero n] [NeZero m] (π : AutoFamily F n) (τ : AutoFamily F m)
    (hp : π.Tempered) (ht : τ.Tempered) (hp' : π.SphericalAE) (ht' : τ.SphericalAE) :
    PairLaw π τ
  generic {n : ℕ} [NeZero n] (π : AutoFamily F n) : π.Tempered → π.Generic
  tempered_dual {n : ℕ} [NeZero n] (π : AutoFamily F n) : π.Tempered → π.dual.Tempered

end OAI.NumberTheory.Langlands.RS
