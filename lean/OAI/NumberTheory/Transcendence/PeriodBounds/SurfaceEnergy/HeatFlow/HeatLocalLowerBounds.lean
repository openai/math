module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatL2Fields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.OrientedCost

/-!
# Local semicontinuity — *Arithmetic estimates* C.21
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

section
variable {S : Type} [TopologicalSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  {X : Type*} [MetricSpace X]

structure FieldOn {p : T → S} (ρ : deck p →* (X ≃ᵢ X)) (s : Set S) (f : T → X) : Prop where
  eqv (γ : deck p) (x : T) (hx : p x ∈ s) : f (γ.val x) = ρ γ (f x)
  lip (c : Tile T) : LocallyLipschitzOn (c.source ∩ (p ∘ c) ⁻¹' s) (f ∘ c)

variable [MeasurableSpace S]

/-- Cost measure (on s). -/
def CostOn (B : Form X) (p : T → S) (s : Set S) (f : T → X) (μ : Measure S) : Prop :=
  ∀ (c : Tile T) (w : Set ℂ), w ⊆ c.source → MeasurableSet w →
    InjOn (p ∘ c) w → MapsTo (p ∘ c) w s →
    μ ((p ∘ c) '' w) = ∫⁻ z in w, ENNReal.ofReal (B.cost (f ∘ c) z)

variable [ChartedSpace ℂ S] (g : ConformalMetric S)

structure LowerOn (B : Form X) {p : T → S} (ρ : deck p →* (X ≃ᵢ X)) (s : Set S) : Prop where
  gap_apply ⦃f h⦄ (hf : FieldOn ρ s f) (hh : FieldOn ρ s h) (x : T) (hx : p x ∈ s) :
    gap p f h (p x) = dist (f x) (h x)
  integrable ⦃f h⦄ (hf : FieldOn ρ s f) (hh : FieldOn ρ s h)
      ⦃K : Set S⦄ (hK : K ⊆ s) (hc : IsCompact K) :
    IntegrableOn (fun x => gap p f h x ^ 2) K g.area
  cost ⦃f⦄ (hf : FieldOn ρ s f) : ∃ μ, CostOn B p s f μ
  unique ⦃f h⦄ (hf : FieldOn ρ s f) (hh : FieldOn ρ s h)
      (he : EqOn f h (p ⁻¹' s)) ⦃μ ν⦄ (hm : CostOn B p s f μ) (hn : CostOn B p s h ν) :
    μ.restrict s = ν.restrict s
  global ⦃f⦄ (he : Equivariant ρ f) (hf : Lip f) :
    FieldOn ρ s f ∧ CostOn B p s f (B.bill p f)
  lower ⦃f : ℕ → T → X⦄ ⦃h⦄
      (hf : ∀ n, FieldOn ρ s (f n)) (hh : FieldOn ρ s h)
      (hl : ∀ K : Set S, K ⊆ s → IsCompact K →
        Tendsto (fun n => ∫ x in K, gap p (f n) h x ^ 2 ∂g.area) atTop (𝓝 0))
      ⦃μ : ℕ → Measure S⦄ ⦃ν⦄
      (hm : ∀ n, CostOn B p s (f n) (μ n)) (hn : CostOn B p s h ν) :
    ν s ≤ liminf (fun n => μ n s) atTop

end

/-- Lower semicontinuity under local L² convergence on an open set. -/
class LocalLSC : Prop where
  lower
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      (g : ConformalMetric S) {p : T → S} (hp : Reg p) (hp' : Hol p)
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)}
      (hb : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ))
      {s : Set S} (hs : IsOpen s) :
    LowerOn g B ρ s

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
