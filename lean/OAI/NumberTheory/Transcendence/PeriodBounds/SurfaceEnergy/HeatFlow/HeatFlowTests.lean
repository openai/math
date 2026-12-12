module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatVariationalFlow
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalLowerBounds

/-!
# Heat-flow reading aids
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

/-- Lower semicontinuity neighborhoods. -/
class LocalVicinity.{u} : Prop where
  lower
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      (g : ConformalMetric S) {p : T → S} (hp : Reg p) (hp' : Hol p)
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)}
      (hb : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ))
      {s : Set S} (hs : IsOpen s)
      {f} (hf : FieldOn ρ s f) {μ} (hc : CostOn B p s f μ)
      {a} (ha : a < μ s) :
    ∃ K : Set S, K ⊆ s ∧ IsCompact K ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ {h}, FieldOn ρ s h → (∫ x in K, gap p h f x ^ 2 ∂g.area) < ε →
        ∀ {ν}, CostOn B p s h ν → a < ν s

class RelaxVicinity.{u} : Prop where
  lower
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      {f} (hf : Square g ρ f) {a} (ha : a < relax g B ρ f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h}, Square g ρ h → d₂ g p h f < ε → a < relax g B ρ h

/-! ## Additional pins -/

/-- a.e. changes are a.e. changes in a lifted tile. -/
def SheetAE : Prop :=
  ∀
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
    [IsSurface S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    (g : ConformalMetric S) {p : T → S}, Reg p → Hol p →
    ∀ (c : Tile T),
      Tendsto (p ∘ c) (ae (volume.restrict c.source)) (ae g.area)

/-- For operations respecting interpolation:
taking continuous loops to continuous loops already implies continuity. -/
def LoopTest.{u,v} : Prop :=
  ∀ {ι : Type} [Finite ι]
    {X : ι → Type u} [∀ i, MetricSpace (X i)] [∀ i, Space (X i)] [∀ i, CompleteSpace (X i)]
    {Y : Type v} [TopologicalSpace Y]
    (b : (∀ i, X i) → Y),
    (∀ u : ∀ i, C(Circle, X i), Continuous fun z => b (fun i => u i z)) →
    Continuous b

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
