module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# CN

Specification for *Arithmetic estimates*, ℓ 1889, CN characterization of CAT(0).
We include the characterization by triangle comparison to pin the
convention independently.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Scenes
open OAI.NumberTheory.Transcendence.Schanuel
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

/-- Unit interval parametrized geodesic, traversed at constant speed. -/
structure Segment (a b : X) (f : I → X) : Prop where
  left : f 0 = a
  right : f 1 = b
  dist_eq (s t : I) : dist (f s) (f t) = dist s t * dist a b

def Comparison (x y z : X) (a b c : ℂ) : Prop :=
  dist x y = dist a b ∧ dist x z = dist a c ∧ dist y z = dist b c

def side (a b : ℂ) (t : I) : ℂ := (1 - (t : ℝ)) • a + (t : ℝ) • b

/-- CAT(0) by triangle comparison (orient both sides from the common vertex). -/
structure TriangleCAT (X : Type*) [MetricSpace X] : Prop where
  segment : ∀ x y : X, ∃ f, Segment x y f
  compare : ∀ x y z : X, ∀ a b c : ℂ, Comparison x y z a b c →
    ∀ f g, Segment x y f → Segment x z g → ∀ s t : I,
    dist (f s) (g t) ≤ dist (side a b s) (side a c t)

def HalfTest (a b m : X) : Prop :=
  ∀ z, dist z m ^ 2 ≤ 1 / 2 * dist z a ^ 2 + 1 / 2 * dist z b ^ 2 - 1 / 4 * dist a b ^ 2

structure CN.{u} : Prop where
  triangle {X : Type u} [MetricSpace X] : CAT.Space X ↔ TriangleCAT X
  exists_comparison {X : Type u} [MetricSpace X] (x y z : X) :
    ∃ a b c, Comparison x y z a b c
  euclidean (a b : ℂ) :
    Segment a b (side a b) ∧ ∀ t : I, side a b (σ t) = side b a t
  midpoint {X : Type u} [MetricSpace X] [CompleteSpace X]
      (h : ∀ a b : X, ∃ f, Segment a b f) :
    (CAT.Space X ↔ ∀ (a b : X) (f : I → X), Segment a b f → HalfTest a b (f CAT.halfTime)) ∧
      (CAT.Space X ↔ ∀ a b : X, ∃ m, HalfTest a b m)
  segment {X : Type u} [MetricSpace X] [CAT.Space X] (a b : X) (f : I → X) :
    Segment a b f ↔ f = CAT.chord a b
  half {X : Type u} [MetricSpace X] [CAT.Space X] (a b : X) :
    HalfTest a b (CAT.chord a b CAT.halfTime)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Scenes
