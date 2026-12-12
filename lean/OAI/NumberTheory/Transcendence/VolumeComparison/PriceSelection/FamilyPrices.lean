module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.LocalPrices

/-!
# Availability of Books for given Prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open PeriodBounds ExactCosts Filter

/-- For getting Fuels on an actual TI number field. -/
structure Bottle where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  [ti : NumberField.IsTotallyComplex K]
  P : Prices K
  U : Ultrafilter ℕ
  book : Book P U
  σ : K →+* ℂ

attribute [instance] Bottle.field Bottle.nf Bottle.ti

/-- Existence of Books (assembly node). -/
class FamilyPrices : Prop where
  stock {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (P : Prices K) {U : Ultrafilter ℕ} (hU : U.toFilter ≤ atTop) :
    Nonempty (Book P U)
  sample : Nonempty Bottle

namespace Bottle

variable (b : Bottle) {k : ℝ} (hk : 1 ≤ k)

abbrev fuel := b.book.fuel (Wick.simple hk b.book.free) b.σ

lemma fuel_ok [OperatorBounds] :
    (b.fuel hk).k = k ∧ (b.fuel hk).MatchedTemperature ∧ FlagTests.FlagTemplateLaws (b.fuel hk).C :=
  ⟨rfl, b.book.fuel_melted _ _, b.book.fuel_league _ _⟩

end Bottle

/-- Abstract fuel. For actual systems one can use `FamilyPrices.sample` directly. -/
lemma FamilyPrices.load [FamilyPrices] [OperatorBounds] {k : ℝ} (hk : 1 ≤ k) :
    ∃ F : ThermalInput, F.k = k ∧ F.MatchedTemperature ∧ FlagTests.FlagTemplateLaws F.C := by
  obtain ⟨b⟩ := FamilyPrices.sample
  exact ⟨_, b.fuel_ok hk⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
