module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Test
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Budget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Signal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Spectrum
public import OAI.NumberTheory.Langlands.Matched

/-!
# The arithmetic comparison inequality (cut)

For data with matching parameters, there is a threshold at ℓ such that
every centered test yields spectral cost at most the budget.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

class Comparison (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [PeriodRings] (D : Param K → EulerData ℚ) : Prop where
  compare {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} (hd : d.Valid)
    {P : d.I ⊕ d.J → Param (galMask K S)}
    (hp : ∀ i, Reel.Matched ι 0 (d.V i) (P i)) :
    ∃ threshold, ∀ m, d.Test m threshold → d.Centered P m →
      ∃ q, Spectrum D (d.theta P m) m.corr q ∧ q ≤ m.budget d.k d.sharp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
