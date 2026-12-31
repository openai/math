module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates
import OAI.NumberTheory.Langlands.Fair
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI

/-! # Comparing a pennant with its parent -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable {X : Pennant P L G}

theorem Pennant.Valid.runSetup (hx : X.Valid l m)
    (h : l.RunSetup m) : X.label.RunSetup m :=
  ⟨hx.toUnitPhase,h.arith,h.trimmed,h.form⟩

variable [SetupPricesAPI] [RatesAPI]

theorem Pennant.Valid.rates (hx : X.Valid l m) (h : l.RunSetup m) :
    SameRates X.label l :=
  hx.fair_rates h.fair

theorem PennantAPI.of_rates : PennantAPI where
  facts h _ hx :=
    let r := hx.rates h
    ⟨r.slotOK,fun hf => (r.symm.cost hf.eligible).symm⟩

/-- Rank and degree formulas shifted from the reference phase. -/
theorem Pennant.Valid.slot (hx : X.Valid l m) (h : l.RunSetup m)
    {w : ℝ} {f : Profile G} (hf : l.SlotOK (w + X.shift) f) :
    (X.slot w f).rank = f.mass ∧
    (X.slot w f).deg = l.slotCost f + (w + X.shift - f.mass) * f.moment := by
  exact hx.fair_slot h.fair hf

end OAI.NumberTheory.Langlands.FundamentalCurve
