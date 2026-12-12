module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PolynomialGrowth
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.OrientedCost

/-!
# Coast and costs

Assembly interfaces. §§C.10, E.9 etc.

* Proper distance and moment bounds on finite-type surfaces.
* For admissible fields: Dirichlet measure dominated by an
  integrable measure given by any polynomial Lipschitz bound.
  Hence finiteness. The local cost similarly.
* Convexity of the cost in the finite monodromy case.
  Its W-submean property. And scaling of the cost.

`Lub`, `GridBounds`, `CoverEnergyLaws`, `Pearl` are distinct nodes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped unitInterval

universe u v

section

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

def Depth.wallet (r : Depth S) (g : ConformalMetric S) : Measure S :=
  g.area.withDensity fun x => ENNReal.ofReal (r.bound g x ^ 2)

structure Sound (g : ConformalMetric S) : Prop where
  cap : Nonempty (Cap S)
  proper (x : S) (R : ℝ) : IsCompact {y | g.d x y ≤ R}
  area : IsFiniteMeasure g.area
  moment (r : Depth S) : Integrable (fun x => r.bound g x ^ 2) g.area
  wallet (r : Depth S) : IsFiniteMeasure (r.wallet g)

/-- Coastal Dirichlet finiteness, and finiteness of any compatible
local cost. The density and inequalities both make sense in ENNReal. -/
structure Solvent (g : ConformalMetric S) {p : T → S} {X : Type u} [MetricSpace X]
    (ρ : deck p →* (X ≃ᵢ X)) (f : T → X) : Prop where
  hasDirichlet : HasPaste (dirichlet 1) p f (paste (dirichlet 1) p f)
  dirichlet_le (r : Depth S) (hr : r.Span g p f) :
    paste (dirichlet 1) p f ≤ r.wallet g
  finite : IsFiniteMeasure (paste (dirichlet 1) p f)
  hasBill (B : Form X) (hB : B.Local) (h : ∀ γ, B.MapsTo B (ρ γ)) :
    HasPaste B.cost p f (B.bill p f)
  bill_le_dirichlet (B : Form X) (hB : B.Local) (h : ∀ γ, B.MapsTo B (ρ γ)) :
    B.bill p f ≤ (2 : ℝ≥0∞) • paste (dirichlet 1) p f
  bill_le (B : Form X) (hB : B.Local) (h : ∀ γ, B.MapsTo B (ρ γ))
    (r : Depth S) (hr : r.Span g p f) : B.bill p f ≤ (2 : ℝ≥0∞) • r.wallet g
  bill (B : Form X) (hB : B.Local) (h : ∀ γ, B.MapsTo B (ρ γ)) :
    IsFiniteMeasure (B.bill p f)

/-- Coast convexity and W-submean property. -/
structure ThermalShift (g : ConformalMetric S) {p : T → S} {X : Type u} [MetricSpace X] [Space X] [WSpace X]
    (B : Form X) (ρ : deck p →* (X ≃ᵢ X)) : Prop where
  convex ⦃f h : T → X⦄ (hf : Admissible g ρ f) (hh : Admissible g ρ h) (t : I) :
    B.J p (fun x => chord (f x) (h x) t) ≤ (1 - (t : ℝ)) * B.J p f + (t : ℝ) * B.J p h
  mean (F : T → C(Circle, X)) (hF : ∀ z, Equivariant ρ (fun x => F x z))
    (d : Depth S) (hs : ∀ z, d.Span g p (fun x => F x z)) :
    Integrable (fun z => B.J p (fun x => F x z)) OAI.Analysis.Harmonic.circleMeasure ∧
    B.J p (fun x => wCenter (F x)) ≤ ∫ z, B.J p (fun x => F x z) ∂OAI.Analysis.Harmonic.circleMeasure

end

class Lub : Prop where
  sound
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {g : ConformalMetric S} {p : T → S}
    (hc : Coast g p) : Sound g

class GridBounds : Prop where
  solvent
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {g : ConformalMetric S} {p : T → S}
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X]
    {ρ : deck p →* (X ≃ᵢ X)} {f : T → X}
    (hc : Coast g p) (hf : Admissible g ρ f) : Solvent g ρ f

class CoverEnergyLaws : Prop where
  canopy
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {g : ConformalMetric S} {p : T → S}
    {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
    [DiskSpace X] [PureSpace X]
    {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hc : Coast g p)
    (hB : B.Valid) (w : ∀ γ, WMap (ρ γ)) (h : ∀ γ, B.MapsTo B (ρ γ))
    (hfin : (Set.range ρ).Finite) : ThermalShift g B ρ

class Pearl : Prop where
  similarity
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {g : ConformalMetric S} {p : T → S}
    {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
    [DiskSpace X] [PureSpace X]
    {Y : Type v} [MetricSpace Y] [Space Y] [WSpace Y] [CompleteSpace Y]
    [DiskSpace Y] [PureSpace Y]
    {B : Form X} {D : Form Y}
    {ρ : deck p →* (X ≃ᵢ X)} {ρ' : deck p →* (Y ≃ᵢ Y)}
    (hc : Coast g p) (hB : B.Valid) (hD : D.Valid)
    (h : ∀ γ, B.MapsTo B (ρ γ)) (k : ∀ γ, D.MapsTo D (ρ' γ))
    (hfin : (Set.range ρ).Finite) (kfin : (Set.range ρ').Finite)
    {f : T → X} (hf : Admissible g ρ f)
    (e : X → Y) (w : WMap e)
    (r : ℝ) (hr : 0 ≤ r) (hd : ∀ x y, dist (e x) (e y) = r * dist x y)
    (he : Equivariant ρ' (e ∘ f)) : D.J p (e ∘ f) = r ^ 2 * B.J p f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
