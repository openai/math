module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Slot prices with multiplier one

A unit phase in a full arithmetic. Includes the identification needed
in Bessel: P1 kernel height at any broad width minus (width−mass)·moment
equals `slotCost`, and also equals the signal energy.

`Eligible` wraps regularity for legacy naming (no semicontinuity needed).
-/

@[expose] public section

open OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open scoped ENNReal

section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}

/-- Regular. -/
structure Eligible (l : t.Label G) (f : Profile G) : Prop where
  regular : l.Regular f

variable {l : t.Label G} {f : Profile G}

theorem RegularLSC.eligible (h : l.RegularLSC f) : l.Eligible f :=
  ⟨h.1⟩

theorem SlotOK.eligible {w} (h : l.SlotOK w f) : l.Eligible f :=
  ⟨h.regular⟩

theorem SlotOK.all_width (h : l.SlotOK 0 f) (w) : l.SlotOK w f :=
  ⟨h.toFirm, .inr (h.fits.resolve_left (not_lt.mpr f.mass_nonneg))⟩

end

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}

/-- Slot prices of a unit phase. -/
structure Prices (l : t.Label G) (m : PrimeMotion P G) : Prop where
  ambient : Arith.Ambient R
  spectral : IsSpectralEnergy l.energy m.retainedᶜ m.law
  energy_ne_top (f : Profile G) : l.energy f.signal ≠ ∞ ↔ l.Regular f
  slots : l.HasSlots
  firm {f} : l.Regular f → Jet.Firm l f
  cost {f} : l.Eligible f → l.slotCost f = (l.energy f.signal).toReal
  deg {w f} : l.SlotOK w f →
    (l.slots.slot w f).deg = l.slotCost f + (w - f.mass) * f.moment
  kernel {f : Profile G} {w} (hf : l.Eligible f) (hw : f.mass < w) :
    -(t.T w).d (l.kernel w f) =
      ((l.slotCost f + (w - f.mass) * f.moment : ℝ) : EReal)

namespace Prices

variable {l : t.Label G} {m : PrimeMotion P G}
variable {f : Profile G}

theorem broad (h : l.Prices m) (hf : l.Eligible f) {w} (hw : f.mass < w) :
    l.SlotOK w f :=
  ⟨h.firm hf.regular, .inl hw⟩

theorem nonneg (h : l.Prices m) (hf : l.Eligible f) : 0 ≤ l.slotCost f := by
  rw [h.cost hf]
  exact ENNReal.toReal_nonneg

theorem slotOK_iff (h : l.Prices m) {w} :
    l.SlotOK w f ↔ l.Eligible f ∧ (f.mass < w ∨ ∃ B : Box L, f ≤ B.profile) :=
  ⟨fun hf => ⟨hf.eligible, hf.fits⟩, fun ⟨hf,k⟩ => ⟨h.firm hf.regular,k⟩⟩

end Prices
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

class SetupPricesAPI : Prop where
  under
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G}
      [R.Ambient] (h : l.UnitPhase m) :
    l.Prices m
  prices
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G}
      [R.Full] (h : l.UnitPhase m) :
    l.Prices m

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable [SetupPricesAPI]

theorem UnitPhase.prices [R.Full] (h : l.UnitPhase m) : l.Prices m :=
  SetupPricesAPI.prices h

theorem RunSetup.prices (h : l.RunSetup m) : l.Prices m :=
  letI := h.arith
  h.toUnitPhase.prices

theorem RunSetup.ambient (h : l.RunSetup m) : Arith.Ambient R :=
  h.prices.ambient

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
