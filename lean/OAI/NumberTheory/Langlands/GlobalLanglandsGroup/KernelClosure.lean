module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuClosure
public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.StExists.StAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WeakRec.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KExtension
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KBridge
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KRec
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.BZ.BasicTheoryClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.Ram.ClearBreaksClosure
import OAI.NumberTheory.Langlands.Ram.ExtensionClosure
import OAI.RepresentationTheory.Langlands.SCusp.SelfTwistClosure
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.Satake.LawClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open RepresentationTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [PrimeDistribution K] [FullLocal K] [FullLocalLaws K]
  [HasPicard K] [Picard K] [FullLocalPicard K]
  [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.HasSpectra K] [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EulerBounds K] [HasCoeff K]
  [WeakCorr K] [TwistCorr K] [Corr K]


open Kernel

attribute [local instance]
  hasFlath hasNonarchAdmissibility

private theorem op (L : Type) [NontriviallyNormedField L] [LocalFld L]
    [IsUltrametricDist L] : Operations L := by
  have := BZ.basicTheory
  exact ⟨fun σ => σ.toIrr_dual, fun σ _ => σ.toIrr_twist⟩

private theorem site {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) :
    ∃ M, Labels P M := by
  have : ParamFamily.EulerTheory := ParamFamily.eulerTheory
  have : Satake.Law := Satake.law
  have : Satake.Classify := Satake.classify
  have : FiniteRS.PairTheory := FiniteRS.pairTheory
  have : Pu K := PuResult.full (puResult K)
  obtain ⟨M,D⟩ := puDict K ι v P
  exact ⟨M,labels D (globalization F) (op _) (characterExtension F)⟩

/-- Kernel and SU(2)-faithfulness parts of loc:main. -/
public theorem genuineLocal (hst : StExists) : GenuineLocal K := by
  have : LocalReciprocity := localReciprocity
  have : FiniteRS.PairTheory := FiniteRS.pairTheory
  have : BZ.AllClassification := BZ.classification
  have : SCusp.SelfTwist := SCusp.selfTwist
  have : Ram.ExtensionLaws := Ram.extensionLaws
  have hc : Ram.ClearBreaks := Ram.clearBreaks
  have : GenuineWeil K := by
    apply genuine (shrink K) (Kernel.clear K hc)
    intro s
    obtain ⟨_,h⟩ := site K s.P
    exact input h (op _)
  exact genuine_of_st (puDict K (.id _)) hst

public theorem weakRec [GenuineWeil K] : WeakRec K := by
  constructor
  · intro _ _ _ ι v
    obtain ⟨_,h⟩ := site K (.std K ι v)
    exact rec_site h
  · intro _ _ _ ι n _ π v
    have : Pu K := PuResult.full (puResult K)
    exact (Pu.ok ι).arch le_top π v (.std ..)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
