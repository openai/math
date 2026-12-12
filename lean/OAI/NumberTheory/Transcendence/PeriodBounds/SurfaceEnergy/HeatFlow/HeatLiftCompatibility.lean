module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatVariationalFlow

/-!
# Compatibility hedge for finite costs
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric Set Filter Metric
open scoped Topology
open OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory
open scoped NNReal

universe u
variable {k : Kind}

/-- Lift of any variational heat flow and its initial field,
using oriented coordinates. Used in the usual setting (complete,
DiskSpace, PureSpace). -/
inductive HeatLift {X : Type u} [MetricSpace X] [WSpace X] [Space X] :
    (k.Plane → X) → (ℝ → k.Plane → X) → Prop
  | pull
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {p : k.Plane → S} {g : ConformalMetric S}
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      {f : k.Plane → X} (hf : Test g B ρ f)
      {F : ℝ → k.Plane → X} (hF : HeatPath g B ρ f F)
      (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) :
      HeatLift (f ∘ a) (fun t => F t ∘ a)

/-- Lift of an admissible field. -/
inductive FieldLift {X : Type u} [MetricSpace X] [WSpace X] [Space X] : (k.Plane → X) → Prop
  | pull
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {p : k.Plane → S} {g : ConformalMetric S}
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      {f : k.Plane → X} (hf : Admissible g ρ f)
      (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) :
      FieldLift (f ∘ a)

structure Bond : Prop where
  /-- For finite relaxed costs, compatibility of tensor, hence also
  of W isometries and same-lift-gives-same-flow. -/
  tensor
      {k : Kind} {ι : Type} [Fintype ι]
      {X : ι → Type u} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
      [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
      {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
      (b : (∀ i, X i) → Y) (hc : Continuous b)
      (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, Y)),
        (∀ z, b (fun i => u i z) = v z) → b (fun i => wCenter (u i)) = wCenter v)
      {f : ∀ i, k.Plane → X i} {F : ∀ i, ℝ → k.Plane → X i}
      (hf : ∀ i, HeatLift (f i) (F i))
      {g : k.Plane → Y} {G : ℝ → k.Plane → Y}
      (hg : HeatLift g G)
      {m : ConformalMetric k.Plane} (hm : Fits k id m)
      (eq : ∀ᵐ x ∂m.area, b (fun i => f i x) = g x)
      (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ x ∂m.area, b (fun i => F i t x) = G t x
  /-- Upstairs null sets. -/
  ae_iff
      {k : Kind}
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {p : k.Plane → S} {g : ConformalMetric S} (hp : Fleet k p) (hg : Fits k p g)
      {m : ConformalMetric k.Plane} (hm : Fits k id m)
      (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) (P : k.Plane → Prop) :
    (∀ᵐ x ∂m.area, P (a x)) ↔ ∀ᵐ y ∂g.area, ∀ z, p z = y → P z
  /-- If each input field is admissible and a Lipschitz tensor
  transforms their lifts into an equivariant field, the latter
  is admissible too (thus also of finite cost).
  Here even without W compatibility. -/
  adm
      {k : Kind} {ι : Type} [Fintype ι]
      {X : ι → Type u} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
      [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
      {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
      (b : (∀ i, X i) → Y) {L : ℝ≥0} (hb : LipschitzWith L b)
      {f : ∀ i, k.Plane → X i} (hf : ∀ i, FieldLift (f i))
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {p : k.Plane → S} {g : ConformalMetric S}
      {B : Form Y} {ρ : deck p →* (Y ≃ᵢ Y)} (hr : Ready g B ρ)
      (he : Equivariant ρ (fun x => b (fun i => f i x))) :
    Admissible g ρ (fun x => b (fun i => f i x))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
