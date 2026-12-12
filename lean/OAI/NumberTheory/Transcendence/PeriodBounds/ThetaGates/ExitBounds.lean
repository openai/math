module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformShifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimate

/-!
# DiskExit estimate: fuller statement

`Fleet` spells out the principal tail and simultaneous disk
assertions together. `Ledger` is a larger package including `Fleet`,
`ExitEstimate` and supporting clauses for setup and applications.
-/

@[expose] public section

noncomputable section

open Set Metric Filter MeasureTheory Real
open scoped Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Wiener OAI.Analysis.Harmonic

local notation "𝔻" => ball (0:ℂ) 1

/-- Tail distribution and simultaneous realization of exit laws. -/
def Fleet : Prop :=
  (∃! P, Law P) ∧
  ∀ (C B : ℝ), 0 < C →
    ∃ C₁ C₂ c : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧
    ∀ k : ℝ, 1 ≤ k → ∀ (L : Basis), ‖L.toContinuousLinearMap‖ ≤ B →
    ∀ Ω : Set ℂ, IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
    ∀ u : ℂ,
      let s := perforate Ω (fun n => u + L (inc n)) (exp (-C * k))
      IsOpen s ∧
      (∀ (z : ℂ) {P}, Law P → ∀ (A : ℝ), 1 ≤ A →
        (P.prod P).real {ω | C₁ * A * √k < maximum s z ω} ≤ C₂ * exp (-c * A)) ∧
      ∀ {ι : Type} [Fintype ι] (x : ι → ℂ),
        ∃ (f : ℂ → ι → ℂ) (b : Circle → ι → ℂ),
          DifferentiableOn ℂ f 𝔻 ∧ Trace f b ∧ f 0 = x ∧ ∀ i,
            Excursion s (x i) (fun z => f z i) (fun ζ => b ζ i) ∧
            (x i ∈ s → MapsTo (fun z => f z i) 𝔻 s) ∧
            (x i ∉ s → ∀ z, f z i = x i) ∧
            ∀ {P}, Law P →
              (P.prod P).map (landing s (x i)) = circleMeasure.map (fun ζ => b ζ i)

/-- Parallelogram: an open rectangle in linear coordinates. -/
def IsBox (Ω : Set ℂ) : Prop :=
  ∃ (E : Basis) (a b : Plane ℝ), Ω = E '' {v | ∀ i, v i ∈ Ioo (a i) (b i)}

structure Ledger : Prop where
  fleet : Fleet
  estimates : ExitEstimate
  uniform : UniformLatticeExcursions
  box {Ω} (h : IsBox Ω) : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω
  parallel {L : Basis} {Ω} (h : Parallel L Ω) : IsBox Ω
  periods (τ : ℍ) : ∃ L : Basis, Z τ = L
  connected {L : Basis} {Ω}
      (op : IsOpen Ω) (bd : Bornology.IsBounded Ω) (hc : IsConnected Ω)
      {u : ℂ} {r : ℝ} (rp : 0 < r)
      (safe : ∀ z ∈ frontier Ω, ∀ n, r < dist z (u + L (inc n))) :
    IsConnected (perforate Ω (fun n => u + L (inc n)) r)
  integrable {ι : Type} [Fintype ι] {τ β k R} {x : ι → ℂ} (v : Voyage τ β k R x)
      (i : ι) (n : ℕ) :
    Integrable (fun ζ => dist (v.last ζ i) (x i) ^ n) OAI.Analysis.Harmonic.circleMeasure ∧
    Integrable (fun ζ => ‖v.last ζ i‖ ^ n) OAI.Analysis.Harmonic.circleMeasure ∧
    Integrable (fun ζ => ‖inc (v.knot ζ i)‖ ^ n) OAI.Analysis.Harmonic.circleMeasure
  near {ι : Type} [Fintype ι] {τ β k R} {x : ι → ℂ} (v : Voyage τ β k R x) :
    (∀ ζ, ζ ∉ v.hit ↔ ∃ i, v.last ζ i ∈ frontier (v.outer i)) ∧
    ∀ i n, dist (x i) (knotPoint τ β n) ≤ holeRadius 2 k →
      x i ∉ sound τ β k (v.outer i) ∧
      ∀ᵐ ζ ∂OAI.Analysis.Harmonic.circleMeasure, v.last ζ i = x i ∧ (ζ ∈ v.hit → v.knot ζ i = n)
  cost (K : Set ℍ) (hK : IsCompact K) (B : ℝ) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
    ∀ k : ℝ, 1 ≤ k → ∀ τ ∈ K, ∀ {ι : Type} [Fintype ι] {x : ι → ℂ},
      (∀ i, ‖x i‖ ≤ B * √k) → ∀ {β R} (v : Voyage τ β k R x),
        circleMeasure.real v.hitᶜ ≤ Fintype.card ι * (A * exp (-c * R / √k))
  iff_exit {s : Set ℂ} (hs : ExteriorBallDomain s) {z : ℂ} {f : ℂ → ℂ} {b : Circle → ℂ}
      (bdry : Trace f b) (hol : DifferentiableOn ℂ f 𝔻) (cen : f 0 = z)
      {P} (hp : Law P) :
    Excursion s z f b ↔ (P.prod P).map (landing s z) = circleMeasure.map b
  same {ι : Type} [Fintype ι] {τ β k R R'} {x : ι → ℂ}
      (v : Voyage τ β k R x) (w : Voyage τ β k R' x)
      (outer : v.outer = w.outer) (disks : EqOn v.ship w.ship 𝔻) :
    ∀ᵐ ζ ∂OAI.Analysis.Harmonic.circleMeasure, v.last ζ = w.last ζ ∧
      (ζ ∈ v.hit ↔ ζ ∈ w.hit) ∧ v.knot ζ = w.knot ζ

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
