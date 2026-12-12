module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Probes
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors

/-!
GaugeExistence hypothesis for template selection.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

open Presentation Places Tensor Tensor.Flat

/-- For tight conic profiles admitting a source, there is a gauge
(cold models and arithmetic probe agreement), and all the batches of
warm samples give qualified models. -/
def GaugeExistence : Prop :=
  ∀ [Sound] [Frames] [HasCellAction] {v : Profile}, v.Tight → PeriodRelations.Score.Conic v →
    (∃ μ, Source v μ) → Nonempty (Gauge v) ∧
      (∀ {ι : Type} (s : Season ι) (a : Batch s v), (s.warm a).OK)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
