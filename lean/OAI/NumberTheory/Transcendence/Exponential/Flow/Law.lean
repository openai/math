module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OAI.NumberTheory.Transcendence.Exponential.Flow.Core
public import OAI.NumberTheory.Transcendence.Exponential.Flow.HaarDefs
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Quantitative equidistribution on products of matrix quotients

`Law` expresses polynomial decay of bounded-Lipschitz discrepancy,
including the time variable. The distance on each factor in this
specification is `pathDist`. We specify a norm on right-translated
velocities and use the quotient of the corresponding length distance;
in particular any right-invariant Riemannian metric may be used.

`Effective` is a single-group condition without the time variable, using
matrix-displacement tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open MeasureTheory
open Matrix
open scoped Matrix.Norms.Operator

section Single
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℝ)}

/-- Γ has a finite index subgroup of integral matrices. -/
def VirtuallyIntegral (Γ : Subgroup G) : Prop :=
  ∃ Δ ≤ Γ, (Δ.subgroupOf Γ).FiniteIndex ∧ IsIntegralGroup Δ

structure MatTest {Γ : Subgroup G} (f : G ⧸ Γ → ℝ) : Prop where
  bound : ∀ x, |f x| ≤ 1
  lip : ∀ (g : G) x, |f (g • x) - f x| ≤ ‖mat g - 1‖

def Effective (Γ : Subgroup G) (μ : Measure (G ⧸ Γ)) (u : ℕ → G) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 0 < N → ∀ f : G ⧸ Γ → ℝ, MatTest f →
      |(∑ n ∈ Finset.range N, f (u n)) / N - ∫ x, f x ∂μ| ≤ C * (N : ℝ)^(-δ)


/-- A norm for the right velocity, specified on the ambient matrix space;
only its restriction to the Lie algebra matters. -/
structure SpeedNorm (ι : Type) where
  speed : Seminorm ℝ (Mat ι)
  pos : ∀ X, X ≠ 0 → 0 < speed X

/-- Piecewise C¹ path lengths with specified endpoints. Each segment is
specified on the unit interval and may be traversed in either direction.
A curve `c` in the group has right-translated velocity `V` exactly when,
on matrix entries, `c' = V*c`. -/
inductive Route (s : SpeedNorm ι) : G → G → ℝ → Prop
  | segment (c : ℝ → G) (V : ℝ → Mat ι) (cont : ContinuousOn V (Set.Icc 0 1))
      (vel : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt (mat ∘ c)
        (V t * mat (c t)) (Set.Icc 0 1) t) :
      Route s (c 0) (c 1) (∫ t in Set.Icc (0:ℝ) 1, s.speed (V t))
  | symm {x y l} : Route s x y l → Route s y x l
  | trans {x y z l m} : Route s x y l → Route s y z m → Route s x z (l+m)

/-- Quotient path metric on a connected matrix group modulo a discrete subgroup. -/
def pathDist (s : SpeedNorm ι) {Γ : Subgroup G} (x y : G ⧸ Γ) : ℝ :=
  sInf {l | ∃ a b : G, (a : G ⧸ Γ) = x ∧ (b : G ⧸ Γ) = y ∧ Route s a b l}

end Single

variable {J : Type} [Fintype J] {ι : J → Type}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
  {G : ∀ j, Subgroup (GL (ι j) ℝ)}

/-- BL unit ball for the sum metric. -/
structure PathTest (s : ∀ j, SpeedNorm (ι j)) {Γ : ∀ j, Subgroup (G j)}
    (f : unitInterval × (∀ j, G j ⧸ Γ j) → ℝ) : Prop where
  bound : ∀ x, |f x| ≤ 1
  lip : ∀ x y, |f x - f y| ≤ dist x.1 y.1 + ∑ j, pathDist (s j) (x.2 j) (y.2 j)

def sampleTime (N n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (n / (N : ℝ))

lemma sampleTime_val {N n : ℕ} (h : n < N) : (sampleTime N n : ℝ) = n / (N : ℝ) :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    (x := n / (N : ℝ))
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h.le) (by positivity)⟩)

def Law (Γ : ∀ j, Subgroup (G j)) (μ : ∀ j, Measure (G j ⧸ Γ j))
    (s : ∀ j, SpeedNorm (ι j)) (x : ℕ → ∀ j, G j ⧸ Γ j) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 0 < N → ∀ f, PathTest s f →
      |(∑ n ∈ Finset.range N, f (sampleTime N n, x n)) / N -
        ∫ z, f z ∂(volume.prod (Measure.pi μ))| ≤ C * (N : ℝ)^(-δ)


end OAI.NumberTheory.Transcendence.Exponential.Flow
