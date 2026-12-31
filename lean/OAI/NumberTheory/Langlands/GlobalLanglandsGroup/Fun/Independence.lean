module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ops

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.Properties

/-! P6 fun:uniqueness, fun:independence. -/

public section

open Filter

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

/-- Degree-one Satake traces on tails: uniqueness for isobars; linear
independence for unitary cuspidals. -/
structure Independence : Prop where
  unique {F : Type} [Field F] [NumberField F] (I J : Isobar F) :
    (∀ᶠ v in degreeOne F, (I.satake v).sum = (J.satake v).sum) → I = J
  linearIndependent {F : Type} [Field F] [NumberField F] (S : Set (FinPlace F)) :
    S ∈ degreeOne F →
    LinearIndependent ℂ (fun p : TotalCusp F ↦ fun v : S ↦ (p.cusp.satake v).sum)

theorem independence (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [PrimeDistribution K] [HasCoeff K] [Corr K] [WeakCorr K] :
    Independence where
  unique I J := Isobar.unique K (ClosureHom.of (algebraMap ℚ _)) I J
  linearIndependent _ h := Isobar.linearIndependent K (ClosureHom.of (algebraMap ℚ _)) h

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
