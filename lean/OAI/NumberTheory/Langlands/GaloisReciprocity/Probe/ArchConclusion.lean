module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Dial
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FRep.WeightsInd
public import OAI.NumberTheory.Langlands.GrunwaldAPI

import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SplitAngles
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Sky
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Signs

/-!
# Deriving archimedean comparison from sharp score bounds

Uses `FaceBound` only for rational and split imaginary quadratic ground.
The preceding step of reciprocity (split trace) also uses the induction-independent
`SplitAngles` step of this proof before full weak.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup

theorem archMatch_of_faceBound [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [GeoAPI] [SatakeAPI K] [ArchAPI K] [IndGeomAPI] [IndFrobAPI] [Lines K]
    [GrunwaldAPI] [WeightConjugation] [FaceBound K] [LiftAPI K]
    [Weak K] [WeakBase K]
    (imag : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ (E : Type) (_ : Field E) (_ : NumberField E),
      ImagSplit E ℓ) :
    ArchMatch K := by
  have := splitAngles K
  have := allAngles K imag
  obtain ⟨_, _, _, h⟩ := imag 2
  exact archMatch K h.1

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
