module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlowProperties
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

/-!
# Stability — *Arithmetic estimates* §C.10 (prose)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u v

/-- Disk-walk heat commutes with ordinary and ultra limits.
We only require existence of walk limits with uniform estimates
(which follow e.g. from a common plane bound). -/
class Stability : Prop where
  ordinary {k : Kind} {X : Type u} [MetricSpace X] [WSpace X]
      [DiskSpace X] [CompleteSpace X]
      {ι : Type v} (l : Filter ι) [l.NeBot] {f : ι → k.Plane → X} {h : k.Plane → X}
      (hf : ∀ i, Lit (f i))
      (ht : ∀ T : ℝ, ∃ P A, ∀ i, Track (f i) P T A)
      (hl : ∀ x, Tendsto (fun i => f i x) l (𝓝 (h x))) :
    Lit h ∧
    TendstoLocallyUniformlyOn
      (fun i => Function.uncurry (flow (f i))) (Function.uncurry (flow h)) l (Ici 0 ×ˢ univ) ∧
    ∀ P T A, (∀ i, Track (f i) P T A) → Track h P T A
  ambient {k : Kind} {ι : Type v} {X : ι → Type u}
      [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, DiskSpace (X i)]
      (l : Filter ι) [l.NeBot]
      {Y : Type u} [MetricSpace Y] [WSpace Y] [DiskSpace Y] [CompleteSpace Y]
      {Z : Type u} [MetricSpace Z]
      (b : ∀ i, X i → Z) (a : Y → Z) (hb : ∀ i, Isometry (b i)) (ha : Isometry a)
      (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, Y)),
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x y : Circle, dist x y < δ → ∀ i, dist (u i x) (u i y) < ε) →
        TendstoUniformly (fun i => b i ∘ u i) (a ∘ v) l →
        Tendsto (fun i => b i (wCenter (u i))) l (𝓝 (a (wCenter v))))
      {f : ∀ i, k.Plane → X i} {h : k.Plane → Y}
      (hf : ∀ i, Lit (f i))
      (ht : ∀ T : ℝ, ∃ P A, ∀ i, Track (f i) P T A)
      (hl : ∀ x, Tendsto (fun i => b i (f i x)) l (𝓝 (a (h x)))) :
    Lit h ∧
    TendstoLocallyUniformlyOn
      (fun i => b i ∘ Function.uncurry (flow (f i)))
      (a ∘ Function.uncurry (flow h)) l (Ici 0 ×ˢ univ) ∧
    ∀ P T A, (∀ i, Track (f i) P T A) → Track h P T A
  ultra {k : Kind} {ι : Type v} {X : ι → Type u}
      [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, DiskSpace (X i)]
      [∀ i, CompleteSpace (X i)]
      (U : Ultrafilter ι) (o : ∀ i, X i)
      [WSpace (UL U o)] [DiskSpace (UL U o)] [CompleteSpace (UL U o)]
      (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, UL U o)),
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x y : Circle, dist x y < δ → ∀ i, dist (u i x) (u i y) < ε) →
        (∀ z : ι → Circle, ∀ w, Tendsto z U (𝓝 w) →
          UL.Lim (fun i => u i (z i)) (v w)) →
        UL.Lim (fun i => wCenter (u i)) (wCenter v))
      {f : ∀ i, k.Plane → X i}
      (hf : ∀ i, Lit (f i))
      (ht : ∀ T : ℝ, ∃ P A, ∀ i, Track (f i) P T A) :
    (∀ x : k.Plane, ∀ B : ℝ, (∀ᶠ i in (U : Filter ι), dist (f i x) (o i) ≤ B) →
      ∃ h : k.Plane → UL U o, ∀ y, UL.Lim (fun i => f i y) (h y)) ∧
    ∀ h : k.Plane → UL U o, (∀ y, UL.Lim (fun i => f i y) (h y)) →
      Lit h ∧
      (∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → ∀ t, 0 ≤ t → Tendsto s U (𝓝 t) →
        ∀ y : ι → k.Plane, ∀ x, Tendsto y U (𝓝 x) →
        UL.Lim (fun i => flow (f i) (s i) (y i)) (flow h t x)) ∧
      ∀ P T A, (∀ i, Track (f i) P T A) → Track h P T A

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
