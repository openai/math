module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Prices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.LowerLimit

/-!
# Archimedean prices for a given number field

Clusters choices for the archimedean places into one record. Records
template goodness, provenance in A.1, coherence under conjugation; allows
all Wicks (bottom limit) at a given free UL on positive cloud sizes B=b+1.
For *Arithmetic estimates* (§H, §13).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open PeriodBounds ExactCosts Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {K : Type} [Field K] [NumberField K]

/-- Choices for all complex embeddings (used over TI number fields). -/
structure Book (P : Prices K) (U : Ultrafilter ℕ) where
  free : U.toFilter ≤ atTop
  oil : (K →+* ℂ) → ∀ b, Thermal (tick b)
  support (σ b) : oil σ b ∈ ((P.portion _ (tick_pos b)).law σ).support
  mirror (σ b) : oil (mirror σ) b = (oil σ b).conjugate
  flagTemplateLaws [OperatorBounds] (σ side) : FlagTests.FlagTemplateLaws (PriceSystem.arch (JointSampling.dayBurn U free) side (oil σ))
  melt {k : ℝ} (w : Wick k U) (σ side) : (w.atSide (oil σ) side).MatchedTemperature

namespace Book

variable {P : Prices K} {U : Ultrafilter ℕ} {k : ℝ}
variable (book : Book P U) (w : Wick k U) (σ : K →+* ℂ)

/-- Thermal system inputs at k, using side east. -/
abbrev fuel := w.fuel (book.oil σ)

lemma fuel_melted : (book.fuel w σ).MatchedTemperature :=
  book.melt w σ _

lemma fuel_league [OperatorBounds] : FlagTests.FlagTemplateLaws (book.fuel w σ).C :=
  book.flagTemplateLaws σ _

end Book

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
