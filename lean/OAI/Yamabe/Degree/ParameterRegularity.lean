module

public import OAI.Yamabe.Degree.GaugeDegree
public import OAI.Yamabe.Cohomology.TraceCharts

namespace OAI

set_option autoImplicit false

@[expose] public section

namespace Yamabe.Degree

open Filter Topology Set
open scoped ContDiff
open Yamabe.Gauge Yamabe.Manifolds Yamabe.Fredholm
open Yamabe.Cohomology.AlexanderSpanier

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {M : Type} [TopologicalSpace M]

structure RegularParameterAt (a : AffineAction G X) (f : P → X → Y) (i : ℤ) (h : M → P × a.OrbitSpace)
    (p : P) (x : X) : Prop where
  zero : f p x = 0
  free : a.Free x
  sm : ContDiffAt ℝ ∞ (Function.uncurry f) (p, x)
  fredholm : (linearization a (f p) x).IsFredholm
  index : (linearization a (f p) x).index = i
  surj : Function.Surjective (fderiv ℝ (Function.uncurry f) (p, x))
  isol : ∀ᶠ z in 𝓝 (p, x), f z.1 z.2 = 0 → (z.1, a.orbitProjection z.2) ∈ range h

/-- `M` is open in a moduli space of zeros modulo gauge. Every representative over
`M` is regular (including parameters), free, and vertically Fredholm of index `i`. -/
structure RegularFamily (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : P → X → Y) (i : ℤ)
    (h : M → P × a.OrbitSpace) : Prop where
  aGood : a.Regular
  bGood : b.CompactDerivative
  equiv : ∀ p, Equivariant a b (f p)
  embedding : IsEmbedding h
  reg : ∀ p x, (p, a.orbitProjection x) ∈ range h → RegularParameterAt a f i h p x

/-- Further, the vertical Fredholm orientation is continuous and equivariant at these
representatives. -/
structure OrientedFamily (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : P → X → Y) (i : ℤ)
    (h : M → P × a.OrbitSpace) (o : ∀ p, OrientationField a (f p)) : Prop extends RegularFamily a b f i h where
  plim : ∀ p x, (p, a.orbitProjection x) ∈ range h →
    PairOrientationLimit (𝓝 (p, x)) (fun z => linearization a (f z.1) z.2) (fun z => o z.1 z.2)
      (linearization a (f p) x) (o p x)
  respects : ∀ p x, (p, a.orbitProjection x) ∈ range h → ∀ g, InvariantOrientation a b (f p) (o p) x g

end Yamabe.Degree

end

end OAI
