module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskExcursions

/-!
# LatticeExcursions among lattice holes

Simultaneous disk excursions and knot indices used e.g. for *Arithmetic estimates* Lemma F.19.
Statements `LatticeExcursions` (including fair-cost estimates) and `LatticeExitEstimate`
(disk without truncation).
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory

def knotPoint (τ : ℍ) (β : Plane ℝ) (n : Plane ℤ) : ℂ := Z τ (inc n + β)

def sound (τ : ℍ) (β : Plane ℝ) (k : ℝ) (Ω : Set ℂ) : Set ℂ :=
  perforate Ω (knotPoint τ β) (holeRadius 2 k)

variable {ι : Type}

/-- Outer truncation. The depth parameter `R` guarantees the outer boundary is far. -/
structure Truncation (τ : ℍ) (β : Plane ℝ) (k R : ℝ) (x : ι → ℂ) (Ω : Set ℂ) :
    Prop where
  isOpen : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  convex : Convex ℝ Ω
  start : ∀ i, x i ∈ Ω
  contains : ball 0 R ⊆ Ω
  avoids : ∀ z ∈ frontier Ω, ∀ n, holeRadius 2 k < dist z (knotPoint τ β n)

/-- Finite lists of lattice-hole excursions; whole-list failure on any outer exit.

Representatives of a.e. boundary data chosen everywhere-valid. No correlation
restrictions, apart from having the given simultaneous radial traces.
The admissible outer truncation may even vary per disk view. (Use
`Truncation` here with just the single start of the disk in question.)
-/
structure Voyage [Fintype ι] (τ : ℍ) (β : Plane ℝ) (k R : ℝ) (x : ι → ℂ) where
  outer : ι → Set ℂ
  trunc (i) : Truncation τ β k R (fun _ : Unit => x i) (outer i)
  ship : ℂ → ι → ℂ
  last : Circle → ι → ℂ
  exc (i) : Excursion (sound τ β k (outer i)) (x i) (fun z => ship z i) (fun ζ => last ζ i)

  center : ship 0 = x
  trace : Trace ship last
  holo : DifferentiableOn ℂ ship (ball 0 1)
  last_mem : ∀ ζ i, last ζ i ∈ closure (outer i)
  last_bounded : Bornology.IsBounded (range last)
  last_meas : Measurable last
  hit : Set Circle
  hit_meas : MeasurableSet hit
  knot : Circle → ι → Plane ℤ
  knot_meas : Measurable knot
  knot_finite : (range knot).Finite
  success : ∀ ζ ∈ hit, ∀ i, dist (last ζ i) (knotPoint τ β (knot ζ i)) ≤ holeRadius 2 k
  failure : ∀ ζ, ζ ∉ hit → ∃ i, last ζ i ∈ frontier (outer i)
  fail_zero : ∀ ζ, ζ ∉ hit → knot ζ = 0

local notation "m" => OAI.Analysis.Harmonic.circleMeasure

structure Fair [Fintype ι] {τ β k R} {x : ι → ℂ} (v : Voyage τ β k R x)
    (C ε : ℝ) : Prop where
  cost : circleMeasure.real v.hitᶜ ≤ ε
  last_fourth (i) : (∫ ζ, ‖v.last ζ i‖ ^ 4 ∂m) ≤ C * k^2
  knot_fourth (i) : (∫ ζ, ‖inc (v.knot ζ i)‖ ^ 4 ∂m) ≤ C * k^2
  last_sq (i) : (∫ ζ, ‖v.last ζ i‖ ^ 2 ∂m) ≤ C * k
  disp (i) : (∫ ζ, dist (v.last ζ i) (x i) ^ 2 ∂m) ≤ C * k
  knot_sq (i) : (∫ ζ, ‖inc (v.knot ζ i)‖ ^ 2 ∂m) ≤ C * k

def Voyage.Common [Fintype ι] {τ β k R} {x : ι → ℂ} (v : Voyage τ β k R x) : Prop :=
  ∃ Ω, (∀ i, v.outer i = Ω) ∧ Parallel (Z τ) Ω ∧ Truncation τ β k R x Ω

class LatticeExcursions : Prop where
  bay {ι : Type} {τ β k R} {x : ι → ℂ} {Ω}
      (h : Truncation τ β k R x Ω) :
    ExteriorBallDomain (sound τ β k Ω)
  separate {ι : Type} {τ β k R} {x : ι → ℂ} {Ω}
      (h : Truncation τ β k R x Ω) {z} (hz : z ∈ closure Ω)
      {n₁ n : Plane ℤ} (hm : dist z (knotPoint τ β n₁) ≤ holeRadius 2 k)
      (hn : dist z (knotPoint τ β n) ≤ holeRadius 2 k) : n₁ = n
  complete {ι : Type} [Fintype ι] {τ β k R} {x : ι → ℂ} {Ω : ι → Set ℂ}
      (h : ∀ i, Truncation τ β k R (fun _ : Unit => x i) (Ω i))
      (f : ι → ℂ → ℂ) (b : ι → Circle → ℂ)
      (he : ∀ i, Excursion (sound τ β k (Ω i)) (x i) (f i) (b i)) :
    ∃ v : Voyage τ β k R x, v.outer = Ω ∧
      (∀ z i, v.ship z i = f i z) ∧ (∀ᵐ ζ ∂m, ∀ i, v.last ζ i = b i ζ)
  exists_voyage (K : Set ℍ) (hK : IsCompact K) (β : Plane ℝ) :
    ∀ᶠ k in atTop, ∀ τ ∈ K, ∀ {ι : Type} [Fintype ι] (x : ι → ℂ) (R : ℝ),
      ∃ v : Voyage τ β k R x, v.Common ∧
        ∀ i, (x i ∈ sound τ β k (v.outer i) →
                MapsTo (fun z => v.ship z i) (ball 0 1) (sound τ β k (v.outer i))) ∧
             (x i ∉ sound τ β k (v.outer i) → ∀ z, v.ship z i = x i)

  fair (K : Set ℍ) (hK : IsCompact K) (β : Plane ℝ) (B : ℝ) :
    ∃ C, 1 ≤ C ∧ ∀ k, 1 ≤ k → ∀ {ι : Type} [Fintype ι] (ε : ℝ), 0 < ε →
      ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ (x : ι → ℂ), (∀ i, ‖x i‖ ≤ B * Real.sqrt k) →
        ∀ v : Voyage τ β k R x, Fair v C ε
  exists_square (k : ℝ) (hk : 1 ≤ k) {ι : Type} [Fintype ι] (x : ι → ℂ) (R : ℝ) :
    ∃ v : Voyage UpperHalfPlane.I 0 k R x, v.Common ∧
      ∀ i, (x i ∈ sound UpperHalfPlane.I 0 k (v.outer i) →
              MapsTo (fun z => v.ship z i) (ball 0 1) (sound UpperHalfPlane.I 0 k (v.outer i))) ∧
           (x i ∉ sound UpperHalfPlane.I 0 k (v.outer i) → ∀ z, v.ship z i = x i)

class LatticeExitEstimate : Prop where
  ae_disk (B : ℝ) :
    ∃ C : ℝ, ∀ k : ℝ, 1 ≤ k → ∀ x : ℂ, ‖x‖ ≤ B * Real.sqrt k →
      ∃ (f : ℂ → ℂ) (b : Circle → ℂ) (j : Circle → Plane ℤ),
        DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = x ∧ (∀ᵐ ζ ∂m, Radial f ζ (b ζ)) ∧
        Measurable j ∧ (∀ ζ, dist (b ζ) (knotPoint UpperHalfPlane.I 0 (j ζ)) ≤ holeRadius 2 k) ∧
        Integrable (fun ζ => ‖inc (j ζ)‖^2) m ∧ (∫ ζ, ‖inc (j ζ)‖^2 ∂m) ≤ C * k ∧
        Integrable (fun ζ => dist (b ζ) x ^ 2) m ∧ (∫ ζ, dist (b ζ) x ^ 2 ∂m) ≤ C * k

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
