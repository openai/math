module

public import OAI.Yamabe.Gauge.AffineAction
public import OAI.Yamabe.Manifolds.Lie.Adjoint
public import OAI.Yamabe.Gauge.PairOrientation
public import Mathlib.Algebra.BigOperators.Finprod
public import OAI.Yamabe.Degree.IsolatedClusters
public import OAI.Yamabe.Degree.SmoothFamily

namespace OAI

/-!
# Fredholm degree on free affine gauge quotients

`degree a b f K o` is the oriented Fredholm degree of a compact isolated solution set in a
free quotient. Here `a`, `b` are the affine domain and linear target actions,
`f` is the equivariant equation, `K` is an invariant relatively open subset
of its zeros which is compact mod G, and `o` is a choice of orientation,
required continuous and equivariant near K. Degree is defined and invariant
under `OrientedEquation`. At surjective (transverse) isolated solution sets the degree reduces to
counting signed orbits.

`absoluteDegree` is the absolute degree for everywhere orientable problems.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

def Equivariant (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y) : Prop :=
  ∀ g x, f (a.act g x) = b.lin g (f x)

def linearization (a : AffineAction G X) (f : X → Y) (x : X) : OperatorPair (Lie G) X Y :=
  ⟨a.velocity x, fderiv ℝ f x⟩

abbrev OrientationField (a : AffineAction G X) (f : X → Y) :=
  ∀ x, (linearization a f x).Orientation

def InvariantOrientation (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (o : OrientationField a f)
    (x : X) (g : G) : Prop :=
  OperatorPair.isoTransport (linearization a f x) (linearization a f (a.act g x)) (a.lin g) (b.lin g) (Lie.Ad G g)
    (o x) = o (a.act g x)

def ContinuousOrientation (a : AffineAction G X) (f : X → Y) (o : OrientationField a f) : Prop :=
  ∀ x, PairOrientationLimit (𝓝 x) (linearization a f) o (linearization a f x) (o x)

structure IsolatedLocus (a : AffineAction G X) (f : X → Y) (K : Set X) : Prop where
  stable : a.Stable K
  zero : ∀ x ∈ K, f x = 0
  free : ∀ x ∈ K, a.Free x
  compact : IsCompact (a.orbitProjection '' K)
  isolated : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ K

/-- Transverse at every member. -/
def RegularZero (f : X → Y) (K : Set X) : Prop :=
  ∀ x ∈ K, Function.Surjective (fderiv ℝ f x)

structure FredholmDataAt (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (o : OrientationField a f)
    (i : ℤ) (x : X) : Prop where
  sm : ContDiffAt ℝ ∞ f x
  fredholm : (linearization a f x).IsFredholm
  index : (linearization a f x).index = i
  respects : ∀ g, InvariantOrientation a b f o x g
  plim : PairOrientationLimit (𝓝 x) (linearization a f) o (linearization a f x) (o x)

structure OrientedEquation (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (K : Set X)
    (o : OrientationField a f) : Prop extends IsolatedLocus a f K where
  aGood : a.Regular
  bGood : b.CompactDerivative
  equiv : Equivariant a b f
  sound : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, FredholmDataAt a b f o 0 y

section Family

variable {P : Type*} [TopologicalSpace P]

/-- Compact-continuity of isolated solution sets at a parameter. For a family, require this
at every parameter (or throughout a neighborhood). -/
structure IsolatedFamilyAt (a : AffineAction G X) (f : P → X → Y) (K : P → Set X)
    (p : P) : Prop extends IsolatedLocus a (f p) (K p) where
  isol_joint : ∀ x ∈ K p, ∀ᶠ z : P × X in 𝓝 (p,x), f z.1 z.2 = 0 → z.2 ∈ K z.1
  upper : UpperCompact (fun q => a.orbitProjection '' K q) p

structure FamilyDataAt (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : P → X → Y)
    (o : ∀ p, OrientationField a (f p)) (i : ℤ) (p : P) (x : X) : Prop where
  familyC : SmoothFamilyAt f p x
  fredholm : (linearization a (f p) x).IsFredholm
  index : (linearization a (f p) x).index = i
  respects : ∀ g, InvariantOrientation a b (f p) (o p) x g
  plim : PairOrientationLimit (𝓝 (p, x)) (fun z => linearization a (f z.1) z.2) (fun z => o z.1 z.2)
    (linearization a (f p) x) (o p x)

/-- CompactDerivative properties at a parameter. For a family, require at every parameter. -/
structure OrientedFamilyAt (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : P → X → Y)
    (K : P → Set X)
    (o : ∀ p, OrientationField a (f p)) (p : P) : Prop extends IsolatedFamilyAt a f K p where
  aGood : a.Regular
  bGood : b.CompactDerivative
  equiv : Equivariant a b (f p)
  sound : ∀ x ∈ K p, ∀ᶠ z in 𝓝 (p, x), FamilyDataAt a b f o 0 z.1 z.2

end Family

/-- Signed weight at an orbit representative. For transverse isolated solution sets. -/
def weight (a : AffineAction G X) (f : X → Y) (o : OrientationField a f) (x : X) : ℤ :=
  ((linearization a f x).crossSign (o x) : ℤˣ)

/-- Signed count, meant for transverse isolated solution sets. -/
def signedCount (a : AffineAction G X) (f : X → Y) (K : Set X) (o : OrientationField a f) : ℤ :=
  ∑ᶠ z ∈ a.orbitProjection '' K, weight a f o (Quotient.out z)

structure DegreeData (a : AffineAction G X) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] where
  f : X → Y
  isolatedSet : Set X
  orientation : OrientationField a f

/-- Conditions for smooth path of problems, restricting to the unit interval. -/
structure SmoothPath (a : AffineAction G X) (b : SmoothRepresentation G Y)
    (f : ℝ → X → Y) (K : ℝ → Set X) (o : ∀ t, OrientationField a (f t)) : Prop where
  familyAt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ t' in 𝓝 t, OrientedFamilyAt a b f K o t'
  smooth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K t, ∀ᶠ z in 𝓝 (t, x),
    ContDiffAt ℝ ∞ (Function.uncurry f) z

def HomotopicData (a : AffineAction G X) (b : SmoothRepresentation G Y) (d e : DegreeData a Y) :
    Prop :=
  ∃ p : ℝ → DegreeData a Y, p 0 = d ∧ p 1 = e ∧
    SmoothPath a b (fun t => (p t).f) (fun t => (p t).isolatedSet) (fun t => (p t).orientation)

/-- Degree, characterized by invariance under links and value on transverse
isolated solution sets. Equivalently a transverse signed count after sufficiently small
smooth equivariant perturbation. -/
def degree (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y) (K : Set X)
    (o : OrientationField a f) : ℤ :=
  Classical.epsilon fun n => ∃ e : DegreeData a Y, HomotopicData a b ⟨f, K, o⟩ e ∧
    RegularZero e.f e.isolatedSet ∧ n = signedCount a e.f e.isolatedSet e.orientation

/-- Conditions beyond a germ. Does not require orientability. -/
structure FredholmEquation (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (i : ℤ) : Prop where
  aGood : a.Regular
  bGood : b.CompactDerivative
  equiv : Equivariant a b f
  sm : ContDiff ℝ ∞ f
  fredholm : ∀ x, (linearization a f x).IsFredholm
  index : ∀ x, (linearization a f x).index = i

def PreservesOrientation (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (g : G) : Prop :=
  ∀ o, ContinuousOrientation a f o → ∀ x, InvariantOrientation a b f o x g

def Orientable (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y) : Prop :=
  ∀ g, PreservesOrientation a b f g

/-- Absolute degree, meant for global orientable problems. -/
def absoluteDegree (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (K : Set X) : ℕ :=
  Classical.epsilon fun n => ∃ o, ContinuousOrientation a f o ∧ (degree a b f K o).natAbs = n

end Yamabe.Degree

end

end

end OAI
