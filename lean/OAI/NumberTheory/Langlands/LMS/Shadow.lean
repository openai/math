module

public import OAI.NumberTheory.Langlands.LMS.Sections
public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.BTBasic

/-!
# Shadowing of evaluations

Application: `s` evaluations in an arithmetic at a place; `d` samples in
a partial solution to be realized there via an isometric relation R.
If source point has uniformly small tails and scalar bounds guarantee
goodness in the target, then corresponding target point is good
(so its evaluations are specified everywhere). Further, each target
evaluation (on all good points that correspond to source points) is
shadowed by a proper filter of source samples, for ranks, gaps and
distances.

`HaveShadows` states existence (under purity at samples). Privately
import `OAI.NumberTheory.Langlands.LMS.CloseShadow` to close.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C}
  {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {ν : Measure Ξ} [IsProbabilityMeasure ν] {K : Ξ → LMS C}

namespace Disintegration

/-- Chop distances can be made essentially uniformly small at some cutoff. -/
def SmallTail (d : Disintegration S μ L) {A} (x : S A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∀ᵐ i ∂μ, dist (d.rep x i) (chop 0 (d.rep x i) t) ≤ ε

end Disintegration

/-- Shadowing at `j`, and transfer of goodness from tail bounds. -/
structure EvalShadow [TopologicalSpace Ξ] (d : Disintegration S μ L) (s : Sections T ν K)
    (R : S.Rel T) (j : Ξ) where
  good : s.AllBounded → ∀ ⦃A⦄ ⦃x : S A⦄ ⦃y⦄, R.has x y → d.SmallTail x → s.Good y
  filter : Filter Ω
  [neBot : filter.NeBot]
  le_ae : filter ≤ ae μ
  tendsto_rk {A} {x : S A} {y} : R.has x y → s.Good y →
    Tendsto (fun i => rk (d.rep x i)) filter (𝓝 (rk (s.rep y j)))
  tendsto_dist {A} {x x' : S A} {y y'} : R.has x y → R.has x' y' → s.Good y → s.Good y' →
    Tendsto (fun i => dist (d.rep x i) (d.rep x' i)) filter (𝓝 (dist (s.rep y j) (s.rep y' j)))
  tendsto_gap {A} {x x' : S A} {y y'} : R.has x y → R.has x' y' → s.Good y → s.Good y' →
    Tendsto (fun i => gap (d.rep x i) (d.rep x' i)) filter (𝓝 (gap (s.rep y j) (s.rep y' j)))

attribute [instance] EvalShadow.neBot

universe u v w

class HaveShadows : Prop where
  exists_evalShadow {C : Ac.{u}} [Tensor C] [Rows C] {S T : LMS C}
    {Ω : Type v} {Ξ : Type w} [MeasurableSpace Ω] [MeasurableSpace Ξ] [TopologicalSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C} [∀ i, (L i).Pure]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {K : Ξ → LMS C} [∀ j, (K j).Pure]
    (d : Disintegration S μ L) (s : Sections T ν K) {R : S.Rel T} (h : R.Isometric) (j : Ξ) :
    Nonempty (EvalShadow d s R j)

export HaveShadows (exists_evalShadow)

end OAI.NumberTheory.Langlands.LMS
