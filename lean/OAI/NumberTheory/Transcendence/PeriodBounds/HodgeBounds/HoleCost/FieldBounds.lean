module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.AffineHoles
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ConfigurationCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace Metric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT

universe u

/-- Admissible field, constant on holes. -/
class HoleUpper : Prop where
  bound {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U] {p : U → S}
      {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
      [DiskSpace X] [PureSpace X] [Nonempty X]
      {g : ConformalMetric S} {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} {f : U → X}
      {I : Type} [Finite I] {P : I → Port S} {x : I → U} :
    Coast g p → B.Valid → (∀ γ, WMap (ρ γ)) → (∀ γ, B.MapsTo B (ρ γ)) →
    (Set.range ρ).Finite → Legal P → (∀ i, p (x i) = (P i).center) →
    Admissible g ρ f → FlatOnDisks p P f →
    ConfigurationCostLaw ρ P x (f ∘ x) ∧ fare ρ P x (f ∘ x) ≤ B.J p f

/-- Quantitative bound for a pair of affine holes, in terms of
oscillation on slightly larger disks. -/
class Jacket : Prop where
  bound {U : Opens ℂ}
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] {p : T → U}
      {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
      [DiskSpace X] [PureSpace X] [Nonempty X]
      {g : ConformalMetric U} {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} {f : T → X}
      (hc : Coast g p) (hB : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ)) (hf : Admissible g ρ f)
      (r : Roof p) (hk : r.ψ.ker ≤ ρ.ker)
      {x y : T} {s t : deck r.b → X}
      (hs : ∀ γ, s (r.ψ γ) = ρ γ (f x)) (ht : ∀ γ, t (r.ψ γ) = ρ γ (f y))
      {l w D : ℝ} (hw : 0 < w)
      (tw : Twins U (p x) (p y) (l + w))
      (hd : ∀ z ∈ ({x,y} : Set T), ∀ a ∈ closedBall 0 (Real.exp (l + w)),
        dist (f (window p z a)) (f z) ≤ D) :
    r.tab (r.q x) (r.q y) l s t ≤ B.J p f + (2 * (Real.pi / w)) * D^2

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
