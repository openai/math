module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjection

/-! # Activation data and the diamond
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {α : Type}

/-- Candidate activations: bare data in every cap interval.
Only the entries at positive width will matter.
A separate predicate specifies their provenance, at which point
the results below may be asserted. -/
structure Activation (B : Batch α) where
  red (t : Therm) : BandFamily B t Unit
  plus (t : Therm) : ComplexBandFamily B t Unit

namespace LimitStates.Batch

variable (B : Batch α) [B.VanishingBatch]

def marker (t : Therm) : BandFamily B t Unit :=
  fun i => StateSpace.marker (B.arena i) t

variable [Arena.Facts]

abbrev M (t : Therm) := (B.marker t).obj

abbrev MC (t : Therm) := (B.M t).toComplex

end LimitStates.Batch

namespace Activation

variable {B : Batch α} (a : Activation B)

/-- Reflection. -/
def minus (t : Therm) : ComplexBandFamily B t Unit := (a.plus t).conj

variable [Arena.Facts]

abbrev R (t : Therm) := (a.red t).obj

abbrev RC (t : Therm) := (a.R t).toComplex

abbrev P (t : Therm) := (a.plus t).obj

abbrev N (t : Therm) := (a.minus t).obj

variable {ι : Type} [Finite ι]

/-- Compatibility with clipping. -/
structure Slices (x : ∀ t, FullBand B t ι) : Prop where
  low (t : Therm) (s : t.Span) : 0 < (t.bottom s).width →
    (x t).sliceLow s = x (t.bottom s)
  high (t : Therm) (s : t.Span) : 0 < (t.top s).width →
    (x t).sliceHigh s = x (t.top s)

variable [B.VanishingBatch]

/-- Purity, order and resonance across an edge. -/
structure Edge {t : Therm} (x y : FullBand B t ι) : Prop where
  pure : y.Pure
  le : x ≤ y
  length : y.length - x.length = algebraMap ℝ _ t.width
  sq : x.sq y = algebraMap ℝ _ (t.width ^ 2)

/-- Pointwise validity with uniform decay. -/
structure MaxwellEstimates (K : LogScale B.U) {t : Therm} (b : Bond) (x : BandFamily B t ι) : Prop where
  close (i) : (x i).Close b (K.height i)
  tails (i) : (x i).Tails b .high 0

/-- The complementary activation diamond at positive width. -/
structure Diamond (K : LogScale B.U) (t : Therm) (b : Bond) : Prop where
  red (i) : (a.red t i).RMaxwell
  plus (i) : (a.plus t i).Maxwell
  minus (i) : (a.minus t i).Maxwell
  red_glows : MaxwellEstimates K b (a.red t)
  plus_glows : MaxwellEstimates K b (a.plus t)
  minus_glows : MaxwellEstimates K b (a.minus t)
  red_edge : Edge (B.M t) (a.R t)
  /-- The real length gain survives on the residue band of log-width one. -/
  digit (J : α → Region) : B.Box J (-1) 0 →
    (B.M t).Resolved (a.R t) J
  plus_edge : Edge (B.MC t) (a.P t)
  minus_edge : Edge (B.MC t) (a.N t)
  right : Edge (a.N t) (a.RC t)
  up : Edge (a.P t) (a.RC t)
  real_marker : (B.M t).Pure
  /-- Includes the meet and join formulas. -/
  center : Grid.Center (B.MC t) (a.RC t) (a.P t) (a.N t)
  D : (a.P t).D (a.N t) = algebraMap ℝ _ t.width
  D' : (a.N t).D (a.P t) = algebraMap ℝ _ t.width
  sq : (a.N t).sq (a.P t) = algebraMap ℝ _ (2 * t.width ^ 2)

/-- The complementary activation result. -/
structure TracedActivation (K : LogScale B.U) (bd : Therm → Bond) : Prop where
  trace : B.Trace K
  diamond (t : Therm) : 0 < t.width → a.Diamond K t (bd t)
  marker : Slices B.M
  markerC : Slices B.MC
  red : Slices a.R
  redC : Slices a.RC
  plus : Slices a.P
  minus : Slices a.N

abbrev Mark {t : Therm} (W : Square B t) : Prop :=
  Grid.Mark W (B.MC t) (a.RC t) (a.P t) (a.N t)

end Activation
end OAI.NumberTheory.Transcendence.PeriodBounds
