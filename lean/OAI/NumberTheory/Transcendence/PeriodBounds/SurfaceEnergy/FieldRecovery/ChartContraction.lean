module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricFields

/-!
# Contraction version of the paired inequality (chart)

Statement. For *Arithmetic estimates*.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

class ChartContraction.{u} : Prop where
  contract
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {U K : Set ℂ} (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
      {B C : Form X} (hB : B.Valid) (hC : C.Valid) {f g : ℂ → X}
      (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
      {t : ℂ → I} (ht : LocallyLipschitzOn U t) (hz : ∀ z ∈ U \ K, t z = 0)
      (hc : ∀ x ∈ U, ∀ y ∈ U,
        dist (signed f g t x) (signed f g t y) ≤ dist (gap f g x) (gap f g y)) :
      diff B K f (meet f g t) + diff C K g (meet g f t) ≤ 0

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
