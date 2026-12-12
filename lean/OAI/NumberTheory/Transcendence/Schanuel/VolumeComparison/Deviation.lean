module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small
public import OAI.NumberTheory.Transcendence.Schanuel.Places.JointMean
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowTests
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Volume

/-!
# Truncated deviation of thermal volume

For a matrix with scored columns, we bound the archimedean mean of the
truncated absolute deviation of thermal volume from its cold value.
The estimate uses the matrix height, an operator norm bound and product
probabilities for the active columns. It is uniform in the truncation
level. The matrix has no analytic phase parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison

open OAI.NumberTheory.Transcendence.PeriodRelations

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical

open ModeTests Presentation

def error (t d R p e g : ℝ) : ℝ :=
  1000000 * d * (t*p + g + t^2 * Real.log d/g + t + R + e)

class DeviationBound : Prop where
  compare {μ : Places.Law} {v : Profile} (ht : v.Tight) (hc : Score.Conic v)
      {t : ℝ} (b : Places.JointMean μ v t) (side : Side)
      {X : Type} [Fintype X] (r : RowTest X)
      {d p e g : ℝ} (hd : 1 ≤ d) (hg : 0 < g)
      (hs : Score.IsScore r.g.portLayout.net r.score)
      (hr : r.HasRoom d) (ha : MatrixHeight.MeanBound μ p r.g.mat)
      (hm : ∀ σ, (r.eval σ).Small e d)
      (M : ℝ) :
    b.arch (fun w => min M
      |(r.eval w.σ).total ⟨t, w.P, side⟩ -
        r.g.coldTotal v side (fun j => t * r.score j)|)
      ≤ error t d r.g.portLayout.rad p e g

end OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison
