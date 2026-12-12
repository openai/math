module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitHeight
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.EndpointStability
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.NormalizedStates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Conjugation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BaseChange

/-!
# Macroscopic pad order: main API umbrella

* `StateLaws`: underlying StateSpace theory.
* `FullBand.Core`: full band convention, order calculus.
* `FullBand.Propagation`: purity and saturation.
* `FullBand.Lens`: stability on intervals.
* `FullBand.BandStepComparison`: comparison to steps.
* `FullBand.Numeric`: digit margin and elementary transformations.
* `FullBand.Scalars`: Maxwell dilations.

See imported modules for transfer API for numerous operations, preservation of
the Maxwell predicate by operations, etc.
Additional results on averages and nested windows not in this umbrella.
Following *Arithmetic estimates* and *p-adic Schanuel*;
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

class FullBandLaws : Prop where
  pad : StateLaws
  scalars : FullBand.Scalars
  foot : FullBand.BandStepComparison
  lens : FullBand.Lens
  propagation : FullBand.Propagation

attribute [instance] FullBandLaws.pad FullBandLaws.scalars FullBandLaws.foot FullBandLaws.lens FullBandLaws.propagation

end OAI.NumberTheory.Transcendence.PeriodBounds
