module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Pole
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.AnalyticClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Generic
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.BuildPacket
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Collapse
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.FinitePass
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.ArchPass
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpectrumClosure
import OAI.NumberTheory.Langlands.BZ.ProductDual
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.ArchGL.ClosureDecay
import OAI.RepresentationTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.ArchRS.FEClosure
import OAI.NumberTheory.Langlands.Arch.PrincipalClosure
import OAI.NumberTheory.Langlands.Arch.IntegralClosure
import OAI.NumberTheory.Langlands.AutoClosure
import OAI.NumberTheory.Langlands.BZ.BasicTheoryClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.BZ.ExponentBoundClosure
import OAI.NumberTheory.Langlands.BZ.RankTwoClosure
import OAI.NumberTheory.Langlands.FiniteRS.Closure
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure
import OAI.RepresentationTheory.Langlands.GK.Closure
import OAI.NumberTheory.Langlands.MGL.MirabolicClosure
import OAI.NumberTheory.Langlands.MGL.ThetaClosure
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.RS.ArchPadTheory
import OAI.NumberTheory.Langlands.RS.AutoFactorization
import OAI.NumberTheory.Langlands.RS.IntegralFactorization
import OAI.NumberTheory.Langlands.RS.PairTheory
import OAI.NumberTheory.Langlands.RS.UnfoldClosure
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure
import OAI.NumberTheory.Langlands.Satake.UnramifiedClosure
import OAI.NumberTheory.Langlands.Satake.LawClosure

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open RepresentationTheory.Langlands

open Inverse _root_.NumberField

theorem boundedPole : BoundedPole := by
  intro F _ _ n _ hr S π h
  have := principalDense
  have := ArchGL.haveDecay
  have := ArchRS.overlapFE
  have := Arch.principalWh
  have := Arch.decayIntegral
  have := haveAutoGrowth
  have := BZ.basicTheory
  have := BZ.classification
  have := BZ.exponentBound
  have := BZ.rankTwo
  have := FiniteRS.theory
  have := FiniteRS.pairTheory
  have := GK.theory
  have := MGL.haveMirabolic F
  have := MGL.haveTheta F
  have := hasFlath
  have := hasNonarchAdmissibility
  have := RS.haveAutoFactorization F
  have := RS.haveIntegralFactorization F
  have := RS.havePairTheory F
  have := RS.haveUnfolding F
  have := Satake.classify
  have := Satake.unramified
  have := Satake.law
  have ha {m} (σ : HilbDual (MGL m (Adele F))) : σ.loc.SphericalAE :=
    Place.eventually_iff_finite.mp σ.eventually_loc_spherical
  have hs : ∀ v : FinPlace F, SplitsUnitary v.Comp := @fun _ _ _ _ _ hp ht ep et hi hu ↦
    (BZ.unitarizable_of_prodAt hp ht ep et hi hu).1
  have hi : ArchAnalysis F n := archAnalysis (fun _ ↦ RS.haveArchPadTheory _)
  exact h.detection analyticResult.upper hr (fun _ _ τ ↦ ha τ.base)
    (fun _ _ hm τ ↦ h.circle hm (hr _ (by exact_mod_cast hm) τ))
    (violation construction collapse finiteAnalysis hi (fun D ↦ tame D hs hr ha)
      (waveObstacle F n) h)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
