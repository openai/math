module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates

/-! # From spectral energy uniqueness to equality of prices -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections _root_.MeasureTheory

section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]

private theorem rawForward_congr {h h' : Nat.Primes → Measure G} {s : Set Nat.Primes}
    (law : Set.EqOn h h' s) :
    rawForward sᶜ h = rawForward sᶜ h' := by
  funext u v
  unfold rawForward
  rw [compl_compl]
  refine congrArg (_ - ·) (tsum_congr fun q => ?_)
  by_cases hs : q.1 ∈ s
  · rw [law hs]
  · rw [Set.indicator_of_notMem hs,zero_mul,zero_mul]

private theorem rawCross_congr {h h' : Nat.Primes → Measure G} {s : Set Nat.Primes}
    (law : Set.EqOn h h' s) :
    rawCross sᶜ h = rawCross sᶜ h' := by
  unfold rawCross
  rw [rawForward_congr law]

variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable {l' : t'.Label G} {m' : PrimeMotion Q G}

private theorem sameRates_of_energy (h : l.Prices m) (h' : l'.Prices m')
    (he : ∀ f : Profile G, l.energy f.signal = l'.energy f.signal) :
    SameRates l l' := by
  have r : l.Regular = l'.Regular := by
    funext f
    rw [← h.energy_ne_top, ← h'.energy_ne_top, he]
  have e : l.Eligible = l'.Eligible := by
    funext f
    exact propext ⟨fun hf => ⟨r ▸ hf.regular⟩,
      fun hf => ⟨r.symm ▸ hf.regular⟩⟩
  refine ⟨r,e,?_,?_⟩
  · funext w f; exact propext (by rw [h.slotOK_iff, h'.slotOK_iff, e])
  · intro f hf
    rw [h.cost hf, he, h'.cost (e ▸ hf)]

private theorem secondSpectral (h : l.Prices m) (h' : l'.Prices m')
    (same : m.retained = m'.retained)
    (laws : Set.EqOn m.law m'.law m.retained) :
    IsSpectralEnergy l'.energy m.retainedᶜ m.law :=
  ⟨h'.spectral.toIsEnergy, h.spectral.sparse, h.spectral.prob,
    by rw [rawCross_congr laws, same]; exact h'.spectral.mixed,
    h'.spectral.cap⟩

end

public theorem RatesAPI.of_unique
    (hu : ∀
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {s} {j : Nat.Primes → Measure G} {E E'},
      IsSpectralEnergy E s j → IsSpectralEnergy E' s j →
        ∀ f : Profile G, E f.signal = E' f.signal) :
    RatesAPI where
  compare h h' same laws :=
    sameRates_of_energy h h' (hu h.spectral (secondSpectral h h' same laws))

end OAI.NumberTheory.Langlands.FundamentalCurve
