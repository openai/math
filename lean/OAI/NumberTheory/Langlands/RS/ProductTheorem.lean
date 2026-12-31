module

public import OAI.NumberTheory.Langlands.ProductAPI
import OAI.NumberTheory.Langlands.ProductProof
import OAI.NumberTheory.Langlands.RS.PairTheory
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure

/-! Closure: ProductTheorem. -/

public section

namespace OAI.NumberTheory.Langlands.RS

open RepresentationTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

theorem exists_zero_conductor (v : FinPlace F) :
    ∃ ψ : AddCharacter (Place.finite v).Comp, ψ ≠ 1 ∧ ψ.conductor = 0 := by
  exact char_zero_conductor _

theorem haveProductLaw {n m : ℕ} [NeZero n] [NeZero m]
    (π : UCusp F n) (τ : UCusp F m) (hπ : π.loc.Tempered) (hτ : τ.loc.Tempered)
    (c : CompletionLaw π τ) : ProductLaw π τ := by
  have : PairTheory F := havePairTheory F
  have : HasFlath := hasFlath
  have : FiniteRS.PairTheory := FiniteRS.pairTheory
  exact productLaw π τ hπ hτ c

theorem haveProductTheorem (hrs : Theorem F)
    (hr : ∀ n [NeZero n] (π : UCusp F n), π.loc.Tempered) : ProductTheorem F := by
  have : PairTheory F := havePairTheory F
  have : HasFlath := hasFlath
  have : FiniteRS.PairTheory := FiniteRS.pairTheory
  have : BZ.AllClassification := BZ.classification
  exact productTheorem hrs hr

end OAI.NumberTheory.Langlands.RS
