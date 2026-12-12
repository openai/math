module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.OrientedCost

/-!
# Reading the same bill on a finite cover

For the dividing-by-degree convention of *Arithmetic estimates*. No compactness or
connectedness required. The frames for evaluating the measure on
both surfaces are given on a common cover. When the cover trivializes
a field, one can thus compute the density there (using lifted charts)
and divide. Hypothesis: bill is specified in charts on the bottom
surface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

class Glass : Prop where
  divide
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      [MeasurableSpace T] [BorelSpace T]
      {p : U → S} {q : U → T} {b : T → S}
      {X : Type u} [MetricSpace X]
      {B : Form X} {f : U → X}
      (hq : IsLocalHomeomorph q) (hs : Function.Surjective q)
      (hb : IsLocalHomeomorph b) (he : p = b ∘ q)
      {d : ℕ} (hd : 0 < d) (hc : ∀ x, (b ⁻¹' {x}).encard = d)
      (hp : HasPaste B.cost p f (B.bill p f)) :
    HasPaste B.cost q f (B.bill q f) ∧
      B.bill p f univ = B.bill q f univ / d ∧
      B.J p f = B.J q f / d

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
