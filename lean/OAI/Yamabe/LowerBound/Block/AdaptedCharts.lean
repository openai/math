module

public import OAI.Yamabe.LowerBound.Block.BoundaryDistance
public import OAI.Yamabe.MetricCollapse.CometricFamily
public import OAI.Yamabe.LowerBound.CornerCoordinates
public import OAI.Yamabe.LowerBound.AngularSubspace
public import OAI.Yamabe.Surgery.BlockAssembly

/-!
The cuff radius and depth threshold specify adapted product charts. A quotient chart admits
adapted lifts on every sheet meeting the collar of the chosen thickness.
-/

namespace OAI

public section
namespace Yamabe.LowerBound.Block

open Set Filter Topology Manifolds Surgery MetricCollapse BlockPoint
open Pants (boundary cuffL)
open scoped Yamabe.NormedInstances

/-- AdaptedChart pants coordinates for one factor, with vertical subspace.
`frozen` allows ignoring any exponential term in this factor. -/
inductive AdaptedFactor (ρ d : ℝ) (frozen : Prop) :
    Submodule ℝ (ℝ × ℝ) → (ℝ × ℝ → Pants) → ℝ × ℝ → Prop
  | collar (i) {x : ℝ × ℝ} (hx : |x.1| < Klein.width) (hr : x.1 < ρ) :
    AdaptedFactor ρ d frozen angularSubspace (cuffL i) x
  | chart {f : ℝ × ℝ → Pants} {x} (hf : LocalDiffeomorphismAt ⊤ f x) (hx : 3 * d < boundary (f x) ∨ frozen) :
    AdaptedFactor ρ d frozen ⊥ f x

/-- AdaptedChart block chart with vertical subspace. Constructed from two
pants charts, with transverse factor allowed to count as frozen when the
other (X) boundary coordinate is below d/8. -/
inductive AdaptedChart (ρ d : ℝ) :
    Submodule ℝ CornerCoordinates → (CornerCoordinates → BlockPoint) → CornerCoordinates → Prop
  | prod (b : Bool) {V W} {f g : ℝ × ℝ → Pants} {x : CornerCoordinates}
      (hf : AdaptedFactor ρ d (b = false ∧ boundary (g x.2) < d / 8) V f x.1)
      (hg : AdaptedFactor ρ d (b = true ∧ boundary (f x.1) < d / 8) W g x.2) :
      AdaptedChart ρ d (V.prod W) (BlockPoint.mk b ∘ Prod.map f g) x
  | comp {V W p} {h : CornerCoordinates → CornerCoordinates} {x}
      (hp : AdaptedChart ρ d W p (h x))
      (hh : VerticalChange V W h x) :
      AdaptedChart ρ d V (p ∘ h) x

/-- Conditions on a family over the blocks before summing over lifts. -/
structure BlockFamily (ρ d : ℝ) (s : FamilyField BlockPoint) (ε : ℝ) : Prop where
  vanishes_off_thickenedCore : ∀ y, y ∉ thickenedCore ε → s y = 0
  initiallyPositive : ∀ y ∈ core, InitiallyPositive (s y)
  decomposition_on_chart : ∀ {V p x}, AdaptedChart ρ d V p x →
    LocalDecomposition V (s.pull p) x (p x ∈ core ∧ depth (p x) ≤ d)

/-- HasAdaptedLifts quotient chart: all sheets meeting K (at the base value)
have adapted lifts, with a common vertical space. K is typically a
sleeve; defaults to just the core. -/
structure HasAdaptedLifts (ρ d : ℝ) (φ : CornerCoordinates → blockManifold)
    (V : Submodule ℝ CornerCoordinates)
    (x : CornerCoordinates) (K : Set BlockPoint := core) : Prop where
  localDiffeomorphismAt : LocalDiffeomorphismAt ⊤ φ x
  lift : ∀ y ∈ K, blockMap y = φ x →
    ∃ p, AdaptedChart ρ d V p x ∧ p x = y ∧ blockMap ∘ p =ᶠ[𝓝 x] φ

/-- Admits a clean chart. -/
@[expose]
def HasAdaptedChart (ρ d : ℝ) (y : blockManifold) (K : Set BlockPoint := core) : Prop :=
  ∃ φ V x, HasAdaptedLifts ρ d φ V x K ∧ φ x = y

/-- Has a core lift of depth at most d. -/
@[expose]
def NearBoundary (d : ℝ) (y : blockManifold) : Prop :=
  ∃ z ∈ core, blockMap z = y ∧ depth z ≤ d

end Yamabe.LowerBound.Block

end

end OAI
