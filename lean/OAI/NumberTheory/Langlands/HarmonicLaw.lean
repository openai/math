module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.EulerData.Critical
public import OAI.NumberTheory.Langlands.HarmonicCoeff
public import OAI.NumberTheory.Langlands.HilbRep.Isotypic

/-!
# Spectral law for a given harmonic representation

The paper 03 multiplicity theorem in terms of the space of intertwiners.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open EulerData Module
open Complex (I)

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : HilbRep (TimeGroup K))

namespace HilbRep

open Analysis.Langlands

variable (B : OpenSubgroup K) (X : URep (TimeGroup B))

/-- The space M_X(t). -/
abbrev twistedFrom (t : ℝ) := ((H.timeTwist (I*t)).resTime B).From X

def twistedMult (t : ℝ) : ℕ := finrank ℂ (H.twistedFrom B X t)

private lemma zero_tw :
    ((H.timeTwist (I*((0:ℝ):ℂ))).resTime B).rep = (H.resTime B).rep := by
  apply MonoidHom.ext
  intro z
  change (timeExp _ _ • H.ρ _).toLinearMap = (H.ρ _).toLinearMap
  simp [timeExp_apply]

lemma twistedMult_zero :
    H.twistedMult B X 0 = finrank ℂ ((H.resTime B).From X) :=
  congrArg (fun σ : Representation ℂ (TimeGroup B) H => finrank ℂ
    (Representation.IntertwiningMap X.act σ)) (H.zero_tw B)

lemma finite_of_twistedFrom (h : FiniteDimensional ℂ (H.twistedFrom B X 0)) :
    FiniteDimensional ℂ ((H.resTime B).From X) :=
  Eq.mp (congrArg (fun σ : Representation ℂ (TimeGroup B) H => FiniteDimensional ℂ
    (Representation.IntertwiningMap X.act σ)) (H.zero_tw B)) h

end HilbRep

namespace HeckeLFunctions

variable [GalCompact K] [Stabilizers K] [FullLocal K]

/-- Spectra for all unitary parameters, with multiplicities realized in H. -/
class HarmonicLaw : Prop where
  spectrum {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} (X : URep (ZF K ι)) :
    X.cl.dual.euler.HasSpectrum (H.twistedMult (KF K ι) X) X.cl.dual.timeMult
  finite (B : OpenSubgroup K) (X : URep (TimeGroup B)) (t : ℝ) :
    FiniteDimensional ℂ (H.twistedFrom B X t)

namespace HarmonicLaw

variable [HarmonicLaw H]

lemma finite_from (B : OpenSubgroup K) (X : URep (TimeGroup B)) :
    FiniteDimensional ℂ ((H.resTime B).From X) :=
  H.finite_of_twistedFrom B X (finite ..)

variable [EulerBounds K] (h : SpectralAnalyticTheorem)
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} (X : URep (ZF K ι))
include h

lemma analytic :
    X.cl.dual.euler.AnalyticLaw
      (signedSpectrum (H.twistedMult (KF K ι) X) X.cl.dual.timeMult) :=
  h (EulerBounds.tempered _) (spectrum ..)

lemma center :
    X.cl.dual.euler.completed.ord (1 / 2) =
      finrank ℂ ((H.resTime (KF K ι)).From X) := by
  rw [(analytic H h X).ord]
  simp [signedSpectrum, HilbRep.twistedMult_zero]

lemma center_L :
    X.cl.dual.euler.L.ord (1 / 2) =
      finrank ℂ ((H.resTime (KF K ι)).From X) := by
  simpa [HilbRep.twistedMult_zero] using
    (analytic H h X).central (EulerBounds.tempered _) 0

end HarmonicLaw

end HeckeLFunctions

end OAI.NumberTheory.Langlands
