module

public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# Rays and lines

In a complete CAT(0) space, `titsEnd f` gives the direction of a ray.
All speeds including zero are allowed.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

section
variable {X : Type*} [Dist X]

/-- Geodesic ray. No conditions on negative inputs. -/
def IsGeoRay (f : ℝ → X) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
    dist (f s) (f t) = |s - t| * dist (f 1) (f 0)

/-- Geodesic line. -/
def IsGeoLine (f : ℝ → X) : Prop :=
  ∀ s t, dist (f s) (f t) = |s - t| * dist (f 1) (f 0)

end

variable {X : Type*} [MetricSpace X]

/-- Positive direction of a ray or line. -/
def titsEnd (f : ℝ → X) : Tits X :=
  Classical.epsilon fun ξ ↦ ∀ t, 0 ≤ t → ξ.ray (f 0) t = f t

/-- Negative direction of a line. -/
def titsBack (f : ℝ → X) : Tits X :=
  titsEnd fun t ↦ f (-t)

/-- Parallel locus. -/
def GeoParallel (f : ℝ → X) (x : X) : Prop :=
  (titsEnd f).busemann (f 0) x + (titsBack f).busemann (f 0) x = 0

/-- Move along a line. -/
def slide (f : ℝ → X) (x : X) (t : ℝ) : X :=
  if 0 ≤ t then (titsEnd f).ray x t else (titsBack f).ray x (-t)

end OAI.NumberTheory.Langlands
