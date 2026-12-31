module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.InverseMain.InverseMain
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Pole
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
public import OAI.NumberTheory.Langlands.EulerBasic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply.Motion
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply.Local
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalClosure
import OAI.NumberTheory.Langlands.ArchGL.Correspondence
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.BZ.TemperedTheoryClosure
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

theorem inverseMain (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [FullLocal K] [HasPicard K] [HasCoeff K] [Picard K]
    [FullLocalBasic K] [PrimeDistribution K] [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.HasSpectra K]
    [ParamFamily.EulerTheory] (ha : EulerData.SpectralAnalyticTheorem)
    (pu : PuResult K) (hp : BoundedPole) :
    InverseMain K := by
  have := ArchGL.haveCorrespondence
  have := Satake.classify
  have := BZ.classification
  have := BZ.temperedTheory
  have := FiniteRS.pairTheory
  intro F _ _ ι N hw ht
  exact Inverse.Apply.corrTo hw ht (pu ι N hw ht) (Inverse.Apply.geometric K ι)
    (Inverse.Apply.spectral K ι ha) (Inverse.Apply.local_data F) (globalization F) hp

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
