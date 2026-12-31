module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Canonical
public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionAPI
public import OAI.NumberTheory.Langlands.RS.RSFinitePoles
public import OAI.NumberTheory.Langlands.SatakeLaw
public import OAI.NumberTheory.Langlands.Flath

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PreliminaryProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Unitarity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PolesProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Main
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inputs

/-! Assemble P6 ex:main. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [PrimeDistribution K]
  [HasPicard K] [Picard K] [PicardFinite K]
  [FullLocal K] [FullLocalBasic K] [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.HasSpectra K] [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EulerBounds K]
  [_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.HasSolutions K] [HasFlath] [Satake.Law]

attribute [local instance] canonical

theorem result (spec : EulerData.SpectralAnalyticTheorem)
    (bound : ∀ (F : Type) [Field F] [NumberField F], RS.FiniteUpper F) :
    Result K := by
  have := smallKernels K
  have := picardFrob K
  apply result_of_main
  intro F _ _ ι n _ π
  exact HasMatches.main (Preliminary.hasMatches (poles K ι spec) (preliminary K ι)) π
    π.eventually_satake_prod π.eventually_satake_dual π.eventually_satake_twist

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
