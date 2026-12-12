module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Topology.Covering.Basic

/-!
# Surface vocabulary

* We work with small surfaces (`S : Type`); by second countability these
  suffice. `IsSurface S` does not include connectedness.
* A `Tile` maps an open subset of ℂ holomorphically *into* the surface,
  biholomorphically onto an open.
* `ConformalMetric`: smooth conformal metric.
* `deck`, `Reg` (regular connected cover).
* `Cap` (finite type witness).
* `Model`, `Fleet` (uniformization).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

section Surface

class IsSurface (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] : Prop
    extends IsManifold 𝓘(ℂ) ω S where
  t2 : T2Space S := by infer_instance
  second : SecondCountableTopology S := by infer_instance

attribute [instance 100] IsSurface.t2 IsSurface.second

instance : IsSurface ℂ where

instance : IsSurface ℍ where

structure Tile (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    extends OpenPartialHomeomorph ℂ S where
  maximal : toOpenPartialHomeomorph.symm ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

instance [IsSurface S] (s : TopologicalSpace.Opens S) : IsSurface s where

/-- Use exactly the CoeFun of OpenPartialHomeomorph. -/
instance : CoeFun (Tile S) (fun _ => ℂ → S) :=
  ⟨fun c => c.toOpenPartialHomeomorph⟩

abbrev Hol (f : S → T) : Prop := ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f
abbrev HolAt (f : S → T) (x : S) : Prop := ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x

/-- Compactification. -/
structure Cap (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] where
  X : Type
  [top : TopologicalSpace X]
  [charts : ChartedSpace ℂ X]
  [surf : IsSurface X]
  [compact : CompactSpace X]
  ι : S → X
  hol : Hol ι
  embed : IsOpenEmbedding ι
  finite : (range ι)ᶜ.Finite

attribute [instance] Cap.top Cap.charts Cap.surf Cap.compact

/-- Smooth conformal metric, specified by the (length) stretch in each tile.
Stretch values outside tile sources never matter. -/
structure ConformalMetric (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] where
  stretch : Tile S → ℂ → ℝ
  smooth (c : Tile S) : ContDiffOn ℝ ∞ (stretch c) c.source
  pos (c : Tile S) {z : ℂ} (hz : z ∈ c.source) : 0 < stretch c z
  compat (c d : Tile S) {z : ℂ} (hz : z ∈ c.source) (hz' : c z ∈ d.target) :
    stretch c z = stretch d (d.symm (c z)) * ‖deriv (d.symm ∘ c) z‖

namespace ConformalMetric

variable (g : ConformalMetric S)

/-- For `f` holomorphic: preservation of lengths. -/
def Pull (h : ConformalMetric T) (f : S → T) : Prop :=
  ∀ (c : Tile S) (d : Tile T) {z : ℂ} (_ : z ∈ c.source) (_ : f (c z) ∈ d.target),
    g.stretch c z = h.stretch d (d.symm (f (c z))) * ‖deriv (d.symm ∘ f ∘ c) z‖

def IsArea [MeasurableSpace S] (μ : Measure S) : Prop :=
  ∀ (c : Tile S) ⦃s : Set ℂ⦄, MeasurableSet s → s ⊆ c.source →
    μ (c '' s) = ∫⁻ z in s, ENNReal.ofReal (g.stretch c z ^ 2)

/-- Riemannian area: use on surfaces, with Borel measurable space. -/
def area [MeasurableSpace S] : Measure S :=
  Classical.epsilon g.IsArea

/-- Local Lipschitz constant ≤ L at x: for any slightly bigger constant,
a Lipschitz bound in a neighborhood. Stated in tiles. -/
def LipAt {X : Type*} [PseudoMetricSpace X] (f : S → X) (x : S) (L : ℝ) : Prop :=
  ∀ (c : Tile S) ⦃z : ℂ⦄, z ∈ c.source → c z = x →
    ∀ R > L * g.stretch c z, ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z),
      dist (f (c p.1)) (f (c p.2)) ≤ R * dist p.1 p.2

/-- Dual description of intrinsic distance; use `d` on connected surfaces. -/
def ed (x y : S) : ℝ≥0∞ :=
  ⨆ (f : S → ℝ) (_ : ∀ z, g.LipAt f z 1), edist (f x) (f y)

def d (x y : S) : ℝ :=
  (g.ed x y).toReal

end ConformalMetric

end Surface

section Deck

variable {U S : Type} [TopologicalSpace U]

def deck (p : U → S) : Subgroup (U ≃ₜ U) where
  carrier := {γ | ∀ x, p (γ x) = p x}
  one_mem' := fun _ => rfl
  mul_mem' {_ δ} hγ hδ := fun x => (hγ (δ x)).trans (hδ x)
  inv_mem' {γ} hγ := fun x => (hγ (γ.symm x)).symm.trans (congrArg p (γ.apply_symm_apply x))

structure Reg [TopologicalSpace S] (p : U → S) : Prop where
  connected : ConnectedSpace U
  surj : Function.Surjective p
  cover : IsCoveringMap p
  transitive : ∀ ⦃x y : U⦄, p x = p y → ∃ γ : deck p, γ.val x = y

theorem deck_act {p : U → S} (γ : deck p) (x : U) :
    p (γ.val x) = p x := γ.property x

/-- Field in a flat bundle, presented via a representation of
the group of deck transformations of a regular cover. -/
def Equivariant {X : Type*} [PseudoMetricSpace X] {p : U → S}
    (ρ : deck p →* (X ≃ᵢ X)) (f : U → X) : Prop :=
  ∀ γ : deck p, ∀ x, f (γ.val x) = ρ γ (f x)

end Deck

inductive Kind
  | flat
  | hyp

namespace Kind

/-- The model planes; in particular we use Mathlib's metric on ℍ. -/
def Plane : Kind → Type
  | .flat => ℂ
  | .hyp => ℍ

instance : ∀ k : Kind, MetricSpace k.Plane
  | .flat => inferInstanceAs (MetricSpace ℂ)
  | .hyp => inferInstanceAs (MetricSpace ℍ)

instance : ∀ k : Kind, ChartedSpace ℂ k.Plane
  | .flat => inferInstanceAs (ChartedSpace ℂ ℂ)
  | .hyp => inferInstanceAs (ChartedSpace ℂ ℍ)

instance : ∀ k : Kind, MeasurableSpace k.Plane
  | .flat => inferInstanceAs (MeasurableSpace ℂ)
  | .hyp => inferInstanceAs (MeasurableSpace ℍ)

instance : ∀ k : Kind, BorelSpace k.Plane
  | .flat => inferInstanceAs (BorelSpace ℂ)
  | .hyp => inferInstanceAs (BorelSpace ℍ)

instance : ∀ k : Kind, IsSurface k.Plane
  | .flat => inferInstanceAs (IsSurface ℂ)
  | .hyp => inferInstanceAs (IsSurface ℍ)

def coord : (k : Kind) → k.Plane → ℂ
  | .flat => id
  | .hyp => ((↑) : ℍ → ℂ)

def factor : (k : Kind) → k.Plane → ℝ
  | .flat => fun _ => 1
  | .hyp => fun z => (hyp.coord z).im⁻¹

end Kind

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Uniformization of a (possibly noncompact) surface. -/
structure Model (k : Kind) (p : k.Plane → S) : Prop where
  hol : Hol p
  cover : IsCoveringMap p
  surj : Function.Surjective p

/-- As in §C10: flat torus / complete hyperbolic surface of finite type. -/
structure Fleet (k : Kind) (p : k.Plane → S) : Prop extends Model k p where
  cap : Nonempty (Cap S)
  flat : k = .flat → CompactSpace S

/-- Compatibility: working in Euclidean coords on `k.Plane`, the pullback
stretch equals `k.factor`. Expressed in arbitrary tiles. -/
def Fits (k : Kind) (p : k.Plane → S) (g : ConformalMetric S) : Prop :=
  ∀ (c : Tile k.Plane) (d : Tile S) {z : ℂ} (_ : z ∈ c.source) (_ : p (c z) ∈ d.target),
    k.factor (c z) * ‖deriv (k.coord ∘ c) z‖ =
    g.stretch d (d.symm (p (c z))) * ‖deriv (d.symm ∘ p ∘ c) z‖

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
