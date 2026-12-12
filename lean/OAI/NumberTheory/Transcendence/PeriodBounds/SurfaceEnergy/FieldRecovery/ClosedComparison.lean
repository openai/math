module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ClosedCosts

/-!
# Passing unary and binary comparisons to the closed cost
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u v w
variable [Stock] [ExistenceOfSamples.{u}] [ExistenceOfSamples.{v}]

theorem Bound.of_prerequisites : Bound.{u,v} where
  map {S} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hl hm f hf := by
    let := reference S
    have ht := tame S
    obtain ⟨A, _, n⟩ := drips ht.tape
    exact le_of_tendsto_of_tendsto' (drip_tendsto ht (hf.thenLocal hl) A)
      (drip_tendsto ht hf A)
      fun d => ENNReal.ofReal_le_ofReal (hm d.legal (sample d.P f))

theorem Wrap.of_prerequisites [ExistenceOfSamples.{w}] [Charge.{u}] [Charge.{v}] : Wrap.{u,v,w} where
  pair {S} _ _ _ _ X _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hl hm f g hf hg := by
    let := reference S
    have ht := tame S
    obtain ⟨A, _, n⟩ := drips ht.tape
    refine tendsto_nhds_unique (drip_tendsto ht ((hf.pairWith hg).thenLocal hl) A)
      (((drip_tendsto ht hf A).add (drip_tendsto ht hg A)).congr ?_)
    intro d
    rw [← ENNReal.ofReal_add ((Charge.for_fee d.legal X).nonneg _)
      ((Charge.for_fee d.legal Y).nonneg _)]
    exact congrArg _ (hm d.legal (sample d.P f) (sample d.P g)).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
