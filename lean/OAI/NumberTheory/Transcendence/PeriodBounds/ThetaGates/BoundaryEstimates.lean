module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableBoundary

/-!
# Boundary data supplements

Further specification of piecewise geodesic interpolation;
passage of bounded subharmonic comparisons.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory

local notation "𝔻" => ball (0:ℂ) 1
local notation "𝔻'" => closedBall (0:ℂ) 1
local notation "m" => OAI.Analysis.Harmonic.circleMeasure
local notation "R" => Ioo (0:ℝ) 1
local notation "topEdge" => 𝓝[<] (1:ℝ)

open scoped unitInterval

open OAI.NumberTheory.Transcendence.Schanuel.CAT

def turn (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

def Polygon {X : Type*} [MetricSpace X] [Space X] (s : Set X) (c : C(Circle, X)) :
    Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ j : ℤ, ∃ x ∈ s, ∃ y ∈ s,
    ∀ t : I, c (turn ((j+t)/n)) = chord x y t

universe u

structure BoundaryInterpolationLaws : Prop where
  main : BoundaryData.{u}
  simple {X : Type u} [MetricSpace X] (b : Circle → X) (h : (range b).Finite) :
    Simple b ↔ ∀ x : X, NullMeasurableSet (b ⁻¹' {x}) m
  approx {X : Type u} [MetricSpace X] [Space X] (b : Circle → X) (h : Simple b) :
    ∃ c : ℕ → C(Circle, X), ∃ K : ℕ → Set Circle,
      (∀ n, IsCompact (K n) ∧ EqOn (c n) b (K n) ∧ Polygon (range b) (c n) ∧
        (∀ ζ, c n ζ ∈ chords (range b))) ∧
      Tendsto (fun n => circleMeasure.real (K n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0)
  split {X : Type u} [MetricSpace X] (b : Circle → X) (c : C(Circle,X))
      {K} (kc : IsCompact K) (agree : EqOn c b K) (x : X) :
    IsCompact (K ∩ b ⁻¹' {x})
  int_loop {X : Type u} [MetricSpace X] {b} (hb : Simple b) (c : C(Circle,X)) :
    Integrable (fun ζ => dist (c ζ) (b ζ)) m
  kernel_int {z} (hz : z ∈ 𝔻) {f : Circle → ℝ} (hf : Integrable f m) :
    Integrable (fun ζ => kernel z ζ * f ζ) m
  int_dist {X : Type u} [MetricSpace X] [WSpace X] {p q : ℂ → X} {b b'}
      (hp : Solves p b) (hq : Solves q b') : Integrable (fun ζ => dist (b ζ) (b' ζ)) m
  comparison {X : Type u} [MetricSpace X] [WSpace X]
      {p q : ℂ → X} {b b'} (hp : Solves p b) (hq : Solves q b')
      {z} (hz : z ∈ 𝔻) {C} (h : ∀ ζ, kernel z ζ ≤ C) :
    dist (p z) (q z) ≤ C * ∫ ζ, dist (b ζ) (b' ζ) ∂m
  kernel_bound {K} (hK : IsCompact K) (h : K ⊆ 𝔻) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ζ, kernel z ζ ≤ C
  solves_fill {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X] (c : C(Circle,X)) : Solves (fill c) c
  poisson_constant {X : Type u} [MetricSpace X] [Space X] [WSpace X]
      [DiskSpace X] [CompleteSpace X]
      {b : Circle → X} (hb : Simple b) (x : X) (z) (hz : z ∈ 𝔻) :
      dist (disk b z) x ≤ ∫ ζ, kernel z ζ * dist (b ζ) x ∂m
  lap {X : Type u} [MetricSpace X] {b : Circle → X} (hb : Simple b) {ζ} (hζ : LebPoint b ζ) :
    Tendsto (fun r : ℝ => ∫ ξ, kernel (r * (ζ:ℂ)) ξ * dist (b ξ) (b ζ) ∂m)
      topEdge (𝓝 0)
  horizon {u : ℂ → ℝ} {b : Circle → ℝ}
      (hb : Bornology.IsBounded (u '' 𝔻))
      (hi : ∀ r ∈ R, Integrable (fun ζ : Circle => u (r * (ζ:ℂ))) m)
      (h : ∀ r ∈ R, ∀ w ∈ 𝔻, u (r * w) ≤ ∫ ζ, kernel w ζ * u (r * (ζ:ℂ)) ∂m)
      (bi : Integrable b m)
      (hb' : ∀ᵐ ζ ∂m, ∀ d, b ζ < d → ∀ᶠ r : ℝ in topEdge, u (r * (ζ:ℂ)) < d)
      (z) (hz : z ∈ 𝔻) :
    u z ≤ ∫ ζ, kernel z ζ * b ζ ∂m

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
