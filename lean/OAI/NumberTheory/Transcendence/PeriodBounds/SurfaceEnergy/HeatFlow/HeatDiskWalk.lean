module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy

/-!
# Walking on disks (vocabulary)

In *Arithmetic estimates* §C.10 we compare to heat. We reserve `flow` for the putative
pointwise disk-walk limit (at admissible data). It doesn't mention a
quotient or a primitive. The theorem will identify it as a continuous
representative of variational heat.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open Set Metric Filter SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT

variable {k : Kind} {X : Type*} [MetricSpace X] [WSpace X]

/-- Centered holomorphic disk coordinates. -/
structure Rim (x : k.Plane) (r : ℝ) (c : Tile k.Plane) : Prop where
  sub : closedBall 0 1 ⊆ c.source
  zero : c 0 = x
  closedBall : c '' Metric.closedBall 0 1 = Metric.closedBall x r
  sphere : c '' Metric.sphere 0 1 = Metric.sphere x r

/-- One interpolation step; use with r positive, f continuous. -/
def hop (r : ℝ) (f : k.Plane → X) (x : k.Plane) : X :=
  haveI : Nonempty X := ⟨f x⟩
  Classical.epsilon fun y =>
    ∀ c : Tile k.Plane, Rim x r c →
      ∀ u : C(Circle, X), (∀ z : Circle, u z = f (c z)) → y = wCenter u

def walk (r : ℝ) (n : ℕ) (f : k.Plane → X) : k.Plane → X :=
  (hop r)^[n] f

/-- Radius schedule with n·ρ²/4 asymptotic to t, including t=0. -/
def pace (t : ℝ) (n : ℕ) : ℝ :=
  2 * √((t + 1 / (n + 1 : ℝ)) / (n + 1 : ℝ))

/-- Putative disk-walk limit. -/
def flow (f : k.Plane → X) (t : ℝ) (x : k.Plane) : X :=
  haveI : Nonempty X := ⟨f x⟩
  limUnder atTop fun n => walk (pace t n) n f x

/-- Symmetries witnessing homogeneity; not required to be a group action. -/
def IsUniform (f : k.Plane → X) : Prop :=
  ∀ x y : k.Plane, ∃ a : k.Plane ≃ᵢ k.Plane, ∃ b : X ≃ᵢ X,
    Hol a ∧ WMap b ∧ (∀ z, f (a z) = b (f z)) ∧ a x = y

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
