module

public import OAI.NumberTheory.Langlands.ReelRoll
public import OAI.Analysis.Langlands.Age.Tuned
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Spectrum
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse.Arch

/-!
# Pulse spectrum realized as energy
-/

@[expose] public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Roll

open Analysis.Langlands MeasureTheory.Langlands
open GaloisReciprocity.Probe

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

/-- Spectrum cost for centered correlations of tuned functions. Full Haar
probability (no mask renormalization). The second factor in the correlation
is evaluated after right translation by the **inverse** input; this makes no
difference over the reals.

The zero-mean hypothesis drops polar terms in the spectrum cost, and also
implies both age degrees vanish. -/
def Play (S : Roll K) (D : Param K → EulerData ℚ) : Prop :=
  ∀ (q : LieQuotient K) (p : Pulse), p.Basic →
    ∀ {ι : Type} [Fintype ι] (l : ι → q.G → ℝ), (∀ i, Age.Tuned (l i)) →
    ∀ H : K → ℝ,
      (∀ k, H k = ∫ x, ∑ i, l i x * l i (x * (q.proj k)⁻¹) ∂haarProb q.G) →
      (∫ k, H k ∂haarProb K) = 0 →
        ∃ f : ι → Age q.G,
          (∀ i z, f i z = p.a z.1.toAdd * l i z.2) ∧
          (∀ i, Age.H (f i) = 0) ∧ (∀ i, Age.V (f i) = 0) ∧
          Spectrum D (fun k => ∫ u, H (u*k*u⁻¹) ∂haarProb K) p.corr
            (∑ i, (S.score q).Q (f i))

end OAI.NumberTheory.Langlands.Roll
