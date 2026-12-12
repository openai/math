module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Heights and rigidity (specification)

*Arithmetic estimates* B.6–8. Also includes short call calculation for *Arithmetic estimates* K.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open MeasureTheory Filter Set Topology
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice CAT
open scoped unitInterval

universe u v

/-- Nonempty finite selection for the interpolation formula. -/
abbrev GridSet := {s : Finset ℝ // s.Nonempty}

section
variable {X : Type*} [Lattice X] [Book X]

/-- Finite join in the interpolation formula. -/
def interpolant (a b : X) (u : I) (s : GridSet) : X :=
  s.val.sup' s.property fun t =>
    shift a (u * t) ⊓ shift b (((u:ℝ) - 1) * t)

/-- Mesh height. -/
def polygon (u : I) (s : GridSet) (t : ℝ) : ℝ :=
  s.val.sup' s.property fun r => min (u * r) (t + ((u:ℝ) - 1) * r)

/-- A height in the two-chain model. -/
structure Height (a b x : X) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  ribbon (t : ℝ) : shift a (f t) ⊓ shift b (f t - t) ≤ x ∧
    x ≤ shift a (f t) ⊔ shift b (f t - t)

variable [MetricSpace X]

/-- Two heights really represent volume differences and distances; e.g.
the same point is represented by essentially a unique height. -/
structure ReadsHeights (a b x y : X) (f g : ℝ → ℝ) : Prop where
  square_integrable : MemLp f 2 (relative a b)
  diff_integrable : Integrable (fun t => g t - f t) (relative a b)
  volume : vol y - vol x = ∫ t, g t - f t ∂(relative a b)
  law : relative x y = (relative a b).map (fun t => g t - f t)
  sq_integrable : Integrable (fun t => (g t - f t)^2) (relative a b)
  square : dist x y ^ 2 = ∫ t, (g t - f t)^2 ∂(relative a b)
  order : x ≤ y ↔ f ≤ᵐ[relative a b] g
  eq_iff : x = y ↔ f =ᵐ[relative a b] g

structure TwoChains (a b : X) : Prop where
  left (t : ℝ) : Height a b (shift a t) (fun _ => t)
  right (t : ℝ) : Height a b (shift b t) (fun z => z + t)
  translate {x : X} {f} : Height a b x f →
    ∀ t, Height a b (shift x t) (fun z => f z + t)
  join {x y : X} {f g} : Height a b x f → Height a b y g →
    Height a b (x ⊔ y) (fun t => max (f t) (g t))
  meet {x y : X} {f g} : Height a b x f → Height a b y g →
    Height a b (x ⊓ y) (fun t => min (f t) (g t))
  read {x y : X} {f g} : Height a b x f → Height a b y g →
    ReadsHeights a b x y f g

structure GeodesicHeights [Space X] (a b : X) : Prop where
  volume (u : I) : vol (chord a b u) = (1 - (u:ℝ)) * vol a + u * vol b
  law (u v : I) : relative (chord a b u) (chord a b v) =
    (relative a b).map (fun t => ((v:ℝ) - u) * t)
  height (u : I) : Height a b (chord a b u) (fun t => u * t)
  height_poly (u : I) (s : GridSet) : Height a b (interpolant a b u s) (polygon u s)
  grid_directed : NeBot (atTop : Filter GridSet)
  direct (u : I) : Tendsto (interpolant a b u) atTop (𝓝 (chord a b u))
  mesh (u : I) {l : Filter GridSet}
    (h : ∀ (t ε : ℝ), 0 < ε → ∀ᶠ s in l, ∃ r ∈ s.val, |r - t| < ε) :
    Tendsto (interpolant a b u) l (𝓝 (chord a b u)) ∧
    (∀ t, Tendsto (fun s => polygon u s t) l (𝓝 (u * t))) ∧
    (∀ᶠ s in l, ∀ t, |polygon u s t - u * t| ≤ 1 + |t|)

end

/-- Rigidity statements. Even exactness just between a,b suffices;
no convexity of domain needed. And "axes" can be any spanning set. -/
structure LineRigidity (E : Type*) (X : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace X] : Prop where
  ends (f : E → X) (s : Set E) (hc : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ dist x y)
    (a : E) (ha : a ∈ s) (b : E) (hb : b ∈ s)
    (e : dist (f a) (f b) = dist a b)
    (z : E) (hz : z ∈ s) (hz' : z ∈ openSegment ℝ a b)
    (y : E) (hy : y ∈ s) (h : dist (f y) (f z) = dist y z) :
    dist (f y) (f a) = dist y a ∧ dist (f y) (f b) = dist y b
  axes (f : E → X) (hc : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (axes : Set E) (span : Submodule.span ℝ axes = ⊤)
    (exact_axes : ∀ v ∈ axes, ∀ x (t : ℝ), dist (f x) (f (x + t • v)) = dist x (x + t • v)) :
    ∀ x y, dist (f x) (f y) = dist x y

/-- *Arithmetic estimates* B.6, B.7 (geodesic clauses), B.8, and interpolation. -/
structure LinesClaim : Prop where
  heights {X : Type u} [Lattice X] [Book X] [MetricSpace X] [Priced X] (a b : X) :
    TwoChains a b
  chords {X : Type u} [Lattice X] [Book X] [MetricSpace X] [Priced X] [Space X] (a b : X) :
    GeodesicHeights a b
  rigidity (E : Type v) (X : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace X] [Space X] :
    LineRigidity E X

/-- Additional bounded call identity, *Arithmetic estimates* L24082. -/
def BoundedCall : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : ℝ) (_h : ∀ᵐ z ∂μ, |z| ≤ L),
    Integrable (fun z => z ^ 2) μ ∧
    (∀ t : ℝ, Integrable (fun z => (z - t)⁺) μ) ∧
    IntegrableOn (curve μ) (Ioc (-L) L) ∧
    (∫ z, z ^ 2 ∂μ) =
      L ^ 2 - 2 * L * curve μ (-L) + 2 * ∫ t in Ioc (-L) L, curve μ t

end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
