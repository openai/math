module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Adelic gauges

Elementary norm and determinant-cost formalism common to

* the adelic estimates in the growing-cover argument (Paper 1 §R),
* the Minkowski arguments for number fields (in particular Paper 6).

We work on finite-dimensional vector spaces over a field with a system
of absolute values and product formula. Two important instances:

* places of a number field (local degrees, natural logs);
* all local embeddings of an algebraic extension of ℚ, using an integration
  functional, to avoid fixing fields of definition.

Both norms and local determinant costs are defined on the space over the
base field itself, **without** extending scalars to completions.

No inner products, lattices, or measures on the vector spaces are needed to
define the costs here. This is a technical adaptation for proofs of estimates
and is not how targets such as subspace-theorem conclusions are defined.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

/-- A family of absolute values; `P` determines `K`. -/
class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  /-- Normalized absolute values. -/
  abv : P → AbsoluteValue K ℝ
  /-- Mark the archimedean places. -/
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  /-- Weighted sum (or integral); used on light functions only. -/
  mean : (P → ℝ) → ℝ
  /-- Class of functions on which we integrate. -/
  light : (P → ℝ) → Prop

export System (abv IsArch mean)

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Class of functions on which we integrate. -/
abbrev Light (f : P → ℝ) : Prop := System.light f

/-- A cost paid at infinity only. -/
def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0

/-- The mean is positive and linear (on light functions). Product formula.
Only needed in proofs, not definitions; in particular local results do not
require this class. -/
class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f

/-! ## Gauges -/

/-- Unbundled seminorm, at a place. The norms and absolute values are
written as functions; there is no change to any global instances on `V`
or the field when varying the place `v`. -/
structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g

/-- Local gauge: a seminorm for which all linear forms are bounded.
In particular a norm; plain nondegeneracy would not suffice (over an
incomplete base field). -/
structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x

/-- Global gauge: family of seminorms with a light bound for each
element and each linear form. Equivalently in finite dimension with `Laws`, the
norms are comparable to the sup norm in fixed coordinates, up to
`exp` of a light cost. -/
structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x

/-- Height (projective convention; natural log). -/
def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)

variable {ι : Type*}

/-- Local determinant cost with respect to basis `b`, evaluated on
a candidate frame `a`. -/
def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))

/-- Local determinant cost with respect to basis `b`. -/
def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a

/-- The global cost ("λ"). We will prove it can be computed in any
basis. Choice of determinant cost convention at infinity can introduce
`O(n log n)` errors; this definition need not be zero in sup-norm
coordinates.
Intended on finite-dimensional spaces only. -/
def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0

/-! ## Constructions -/

/-- Coordinate sup norm. For empty index sets, relies on Mathlib's
convention that the empty `ℝ` supremum is zero. -/
def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)

/-- Pullback of coordinate sup norm. -/
def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)

/-- A quotient gauge, for a surjective map. -/
def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})

/-- Product (sup) gauge on finitely many copies. -/
def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)

/-- Projective tensor gauge, by universal property: the largest
seminorm here bounded on simple tensors by product of norms. -/
def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }

/-- Dual norm. -/
def dual (v : P) (g : V → ℝ) (f : V →ₗ[K] K) : ℝ :=
  ⨆ x, abv v (f x) / g x

/-- Every nonzero subspace is detected by some linear form; the bound
is required **only on that subspace**. This condition is stable under
passing to subspaces. -/
def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x

end OAI.NumberTheory.Transcendence.Arith.Gauge
