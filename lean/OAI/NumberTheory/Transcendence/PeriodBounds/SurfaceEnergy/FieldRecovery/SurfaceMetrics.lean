module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces

/-!
# A metric tape on a Riemann surface (*Arithmetic estimates* §C.7 vocabulary)

Sampling nets are taken with respect to a reference metric, which in triangle
applications need not be locally bi-Lipschitz equivalent to conformal charts.
All we need is a packing bound and local conformal disks with two-sided size control.
The smooth case also uses locally bi-Lipschitz metrics (`SurfaceMetric.Tame`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric Set Metric Filter
open scoped Topology

/-- A reference metric locally bi-Lipschitz in holomorphic charts. -/
def SurfaceMetric.Tame (S : Type) [MetricSpace S] [ChartedSpace ℂ S] : Prop :=
  ∀ t : Tile S, LocallyLipschitzOn t.source (t : ℂ → S) ∧
    LocallyLipschitzOn t.target t.symm

namespace SurfaceEnergy.FieldRecovery

section
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]

/-- A single conformal chart normalized at scale h. -/
structure Lens (A h : ℝ) (t : Tile S) (r : ℝ) : Prop where
  one_le : 1 ≤ A
  pos : 0 < h
  scale : 0 < r
  source : closedBall 0 r ⊆ t.source
  inner (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    closedBall (t 0) (s ^ A * h / A) ⊆ t '' closedBall 0 (s * r)
  outer (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    t '' closedBall 0 (s * r) ⊆ closedBall (t 0) (A * h * s ^ (1 / A))

/-- Uniform geometry at one scale. -/
def Round (S : Type) [MetricSpace S] [ChartedSpace ℂ S] (A h : ℝ) : Prop :=
  ∀ x : S, ∃ (t : Tile S) (r : ℝ), t 0 = x ∧ Lens A h t r

/-- Reference metric with quadratic packing and round conformal charts. -/
structure Tape (S : Type) [MetricSpace S] [ChartedSpace ℂ S] : Prop where
  round : ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), Round S A h
  pack : ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (ι : Type) (_ : Finite ι) (x : ι → S),
    Pairwise (fun i j => h ≤ dist (x i) (x j)) → (Nat.card ι : ℝ) * h ^ 2 ≤ C

end

/-- Use a metric `d` for measuring sampling, on an already given topological surface. -/
def Taped {S : Type} [t : TopologicalSpace S] [ChartedSpace ℂ S]
    (d : S → S → ℝ) : Prop :=
  ∃ (m : MetricSpace S) (e : t = m.toUniformSpace.toTopologicalSpace), d = m.dist ∧
    @Tape S (m.replaceTopology e) _

end SurfaceEnergy.FieldRecovery

end OAI.NumberTheory.Transcendence.PeriodBounds
