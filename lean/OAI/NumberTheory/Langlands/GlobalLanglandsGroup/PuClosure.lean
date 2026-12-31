module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuSteps
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuCompare
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuDetectorStrict
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuReflect
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuPole
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PolesProof
import OAI.NumberTheory.Langlands.RS.ClosureFinitePoles
import OAI.NumberTheory.Langlands.RS.ClosureTemperedPoles
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuFinish
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharClosure
import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.ArchRS.Independent
import OAI.NumberTheory.Langlands.DetTwist
import OAI.NumberTheory.Langlands.HilbDual.DetTwist
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.HilbRep.IsIso.Iso
import OAI.NumberTheory.Langlands.ArchGL.Correspondence
import OAI.NumberTheory.Langlands.ArchGL.Recognition
import OAI.RepresentationTheory.Langlands.CoreClosure
import OAI.RepresentationTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.ArchRS.IndependentClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.FiniteRS.Closure
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure
import OAI.NumberTheory.Langlands.LocalTateClosure
import OAI.NumberTheory.Langlands.EulerData.AnalyticClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.RS.CuspGenericity
import OAI.NumberTheory.Langlands.RS.PairTheory
import OAI.NumberTheory.Langlands.RS.StrongFE
import OAI.NumberTheory.Langlands.RS.WeakFE
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.Satake.LawClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open RepresentationTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [PrimeDistribution K] [FullLocal K] [FullLocalLaws K]
  [HasPicard K] [Picard K] [FullLocalPicard K]
  [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.HasSpectra K] [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EulerBounds K] [HasCoeff K]

open PuProof ArchRS

private theorem shift :
    ArchShift := by
  have : GammaIndependent := gammaIndependent
  have : PrincipalDense := principalDense
  have : HasArchInd := hasArchInd
  intro L _ _ _ n m _ _ π τ z hz hu
  have ht (χ : LocalChar L) :
      (χ * LocalChar.normPow L z).gamma (stdCharacter L) =
      (χ.gamma (stdCharacter L)).translate z := by
    have := localTate
    exact LocalTateAt.gamma_mul_normPow χ (stdCharacter_ne_one L) z
  rw [pairGamma_eq (((smoothTo_rawData π).of_principal_detTwist _).trans
    (π.rep_detTwist _ hu).symm.smoothTo) (smoothTo_rawData τ),
    pairGamma, rawGamma, rawGamma]
  simp only [map_prod, ← ht]
  simp only [mul_right_comm _ (LocalChar.normPow L z)]

variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

-- Retain `Picard K` throughout for API stability; the proof doesn't need that hypothesis.
set_option linter.unusedSectionVars false in
private theorem both (N : ℕ∞) (hw : WeakCorrTo K ι N) (ht : TwistTo K ι N) :
    PuOK K ι N ∧ FindDict K ι N := by
  have : ParamFamily.EulerTheory := ParamFamily.eulerTheory
  have : LocalReciprocity := localReciprocity
  have := hasFlath
  have := hasNonarchAdmissibility
  have : FiniteRS.Theory := FiniteRS.theory
  have : FiniteRS.PairTheory := FiniteRS.pairTheory
  have : Satake.Law := Satake.law
  have : Satake.Classify := Satake.classify
  have : BZ.AllClassification := BZ.classification
  have : ArchGL.Correspondence := ArchGL.haveCorrespondence
  have : ArchGL.Recognition := ArchGL.haveRecognition
  have : RS.WeakFE F := RS.haveWeakFE F
  have : RS.CuspGenericity F := RS.haveCuspGenericity F
  have : RS.PairTheory F := RS.havePairTheory F
  have : RS.StrongFE F := RS.haveStrongFE F
  have hc : EulerData.SpectralAnalyticTheorem := EulerData.spectralAnalytic
  have hs : Standard F := ⟨fun v => stdCharacter_ne_one _, eventually_conductor_stdCharacter F⟩
  have := RS.haveFiniteUpper F
  have := RS.haveTemperedPoles F
  have g := Forward.geoPole K ι hc
  have ha : PuProof.Analytic K ι := fun X ↦ ⟨g.cont X, g.fe X⟩
  have hp : StrictInput F N := by
    intro v n _ hn π
    exact self_regular g hw hn π v
  have hg := gammaLaw ha hs shift (characterExtension F) hw
  have hf : Reflect K ι N := reflect_roots hg hs.ne hp
  have hd := findDictStrict hw (globalization F) hp hf
  exact ⟨finish hw ht g hg hf hd, hd⟩

/-- P6 pu:main (bounded ranks). -/
public theorem puResult : PuResult K := by
  intro _ _ _ j N hw ht
  exact (both K j N hw ht).1

/-- Local supercuspidal dictionary. -/
public theorem puDict [WeakCorr K] [TwistCorr K] :
    PuProof.FindDict K ι ⊤ := by
  exact (both K ι _ (WeakCorr.upTo ι) (TwistCorr.upTo ι)).2

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
