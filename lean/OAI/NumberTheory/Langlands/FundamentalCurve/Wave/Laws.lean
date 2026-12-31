module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Freq
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Spectral
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.On
public import OAI.NumberTheory.Langlands.DistributionDefs
public import OAI.NumberTheory.Langlands.BetaDefs

/-!
# Wave laws on the full group

The methods of §9 give these from compatible wave laws on Lie quotients.
The full Lévy decomposition (also from those methods) is separate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open _root_.MeasureTheory
open scoped ComplexConjugate

variable (K : Type*) [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]

/-- Core consequences of wave laws. -/
class Laws : Prop where
  basic : Basic (L K) (omega K)
  nonneg {f : TimeGroup K → ℂ} : TimeGroup.CylTest f →
    (∀ z, 0 ≤ (f z).re) → (f 1).re = 0 → 0 ≤ (L K f).re
  spectral : Spectral (L K) freq
  freq_ne_zero (ρ : UDual K) : freq ρ ≠ 0
  reflection (ρ σ : UDual K) :
    (∀ k, conj (ρ.char k) = σ.char k) → (freq ρ).map (-·) = freq σ
  marginal :
    ((omega K).map (fun z => z.1.toAdd)).restrict (Set.Ioi 0) = betaMeasure Set.univ
  distribution (q : LieQuotient K) : IsCentralDistribution (LOn q.proj)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
