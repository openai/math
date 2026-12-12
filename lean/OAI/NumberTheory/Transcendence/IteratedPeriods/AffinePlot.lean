module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.RationalPrincipalOpen
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Charts
public import OAI.NumberTheory.Transcendence.AffineSol
public import OAI.Analysis.AnalyticPlots

/-! # Charts from affine plots on period loci -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Set IntermediateField OAI.Analysis

variable {ι κ : Type} [Fintype ι]

/-- A plot on a locus coming from an affine over a subfield, mapping to a
specified base. -/
structure AffineLocusPlot (P : CF) (x : ι → ℂ) (U : Set (ι → ℂ)) (π : κ → ι)
    (B : RationalPrincipalOpen κ) where
  E : CF
  A : Type
  [ring : CommRing A]
  [algebra : Algebra E A]
  [finiteType : Algebra.FiniteType E A]
  [domain : IsDomain A]
  coordinates : Sol (algebraMap E ℂ) A → ι → ℂ
  hasAnalyticParametrizations : HasAnalyticParametrizations coordinates
  coordinates_mem (z) : coordinates z ∈ U
  baseMap : B.R →+* A
  baseMap_coordinate (z : Sol (algebraMap E ℂ) A) (i) : z (baseMap (B.coordinate i)) = coordinates z (π i)
  source : Sol (algebraMap E ℂ) A
  target : Sol (algebraMap E ℂ) A
  source_coordinates : coordinates source = x
  joined : Joined source target
  target_mem (r) : target r ∈ P
  exists_field_of_definition : ∃ F : CF, F.FG ∧ (∀ r, source r ∈ F) ∧ ∀ r, target r ∈ F

attribute [instance] AffineLocusPlot.ring AffineLocusPlot.algebra AffineLocusPlot.finiteType AffineLocusPlot.domain

end OAI.NumberTheory.Transcendence.IteratedPeriods
