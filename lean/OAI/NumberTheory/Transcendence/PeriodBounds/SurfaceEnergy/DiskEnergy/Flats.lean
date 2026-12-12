module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Flats and disks

Statement for regularity and flats, and annulus and chord
interpolation (*Arithmetic estimates* §C.4). Uses Busemann API from PeriodRelations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

local notation "B" => ball (0 : ℂ) 1
local notation "D" => closedBall (0 : ℂ) 1

section
variable {X : Type*} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]

/-- Remove the longitudinal component. Used at unit speed. -/
def across (l : Line X) (x : X) : X := l.shift (l.pos.bus x) x

/-- Parallel set, packed to make the splitting explicit. -/
structure ParallelSplitting (l : Line X) : Prop where
  line_iff (x : X) :
    x ∈ l.parallel ↔
      ∃ f : ℝ → X, Isometry f ∧ f 0 = x ∧ ∃ C, ∀ t, dist (f t) (l t) ≤ C
  base (t : ℝ) : l t ∈ l.parallel ∧ across l (l t) = l 0 ∧ l.pos.bus (l t) = -t
  zero {x : X} (hx : x ∈ l.parallel) :
    across l x ∈ l.parallel ∧ l.pos.bus (across l x) = 0
  dist_sq {x y : X} (hx : x ∈ l.parallel) (hy : y ∈ l.parallel) :
    dist x y ^ 2 = dist (across l x) (across l y) ^ 2 + (l.pos.bus x - l.pos.bus y)^2
  onto {x : X} (hx : x ∈ l.parallel) (hb : l.pos.bus x = 0) (t : ℝ) :
    ∃ y ∈ l.parallel, across l y = x ∧ l.pos.bus y = t
  subharmonic (u : C(Circle, X)) :
    Subharmonic (l.pos.bus ∘ CAT.fill u) D ∧ Subharmonic (l.neg.bus ∘ CAT.fill u) D
  filled {u : C(Circle, X)} (hu : ∀ z, u z ∈ l.parallel) :
    MapsTo (CAT.fill u) D l.parallel ∧ WeakHarmonic (l.pos.bus ∘ CAT.fill u) D
  same {u v : C(Circle, X)}
    (hu : ∀ z, u z ∈ l.parallel) (hv : ∀ z, v z ∈ l.parallel)
    (h : ∀ z, across l (u z) = across l (v z)) :
    EqOn (across l ∘ CAT.fill u) (across l ∘ CAT.fill v) D

end

/-- A holomorphic self-map of the closed disk preserving its interior. -/
def MetricFlow (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f D ∧ MapsTo f D D ∧ MapsTo f B B

structure FilteredBounds (X : Type*) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] : Prop where
  lip (u : C(Circle, X)) {L : ℝ≥0} (hu : LipschitzWith L u) :
    LocallyLipschitzOn B (CAT.fill u)
  chordal
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    (x y : X) {s : Set S} {f : S → ℝ} (hf : WeakHarmonic f s) (hi : MapsTo f s I) :
    WeakHarmonic (fun z => chord x y (step (f z))) s
  annulus (x y : X) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    let A := {z : ℂ | ‖z‖ ∈ Icc r R}
    let t := fun z : ℂ => (Real.log ‖z‖ - Real.log r) / (Real.log R - Real.log r)
    let path := fun z => chord x y (step (t z))
    let ok := fun u =>
      WeakHarmonic u A ∧ (∀ z, ‖z‖ = r → u z = x) ∧ (∀ z, ‖z‖ = R → u z = y)
    WeakHarmonic t A ∧ MapsTo t A I ∧ ok path ∧ ∀ u, ok u → EqOn u path A
  flat
    {d : Type} [Fintype d] {e : EuclideanSpace ℝ d → X} (he : Isometry e)
    (u : C(Circle, EuclideanSpace ℝ d)) {v : C(Circle, X)} (hv : ∀ z, v z = e (u z)) :
    ∃ f : ℂ → EuclideanSpace ℝ d, EqOn (CAT.fill v) (e ∘ f) D ∧
      (∀ i, WeakHarmonic (fun z => f z i) D) ∧ ∀ z : Circle, f z = u z
  rail (l : Line X) (hl : l.speed = 1) : ParallelSplitting l

def ThermalCalibrationLaw.{u} : Prop :=
  (∀ k : Set ℂ, IsCompact k → k ⊆ B →
    ∃ C : ℝ, ∀ x ∈ k, ∀ y ∈ k, ∃ f g, MetricFlow f ∧ MetricFlow g ∧ InvOn f g D D ∧
      f x = y ∧ ∀ z ∈ D, dist (f z) z ≤ C * dist x y) ∧
  (∀ (X : Type u) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X],
    FilteredBounds X)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
