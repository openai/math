module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ElementaryPatching

/-!
# More price and geometry estimates

Further support for reading *Arithmetic estimates* proofs of F.17 and F.19.
-/

@[expose] public section
noncomputable section

open Metric Set Filter
open scoped UpperHalfPlane Topology Matrix Matrix.Norms.Elementwise

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Level

local notation "𝔻" => ball (0:ℂ) 1

/-- Blockwise singular values give the ones for the total gate.
Thus moment estimates also give moments for this spectrum itself. -/
def BlockSpectrumEstimate : Prop :=
  ∀ (l : Level) (b w τ) (r : l.F → l.A → Bool → ℝ),
    (∀ f p, Receipt (l.block w τ (l.coord b f) p) (r f p)) →
      Receipt (l.total b w τ) (fun i => r i.1 i.2.1 i.2.2)

/-- Preferred outer truncations at scale R. -/
structure Floe (τ : ℍ) (β : Plane ℝ) (Ω : Set ℂ) (C R : ℝ) : Prop where
  parallel : Parallel (Z τ) Ω
  inner : ball 0 R ⊆ Ω
  outer : closure Ω ⊆ closedBall 0 (C*R)
  far : ∀ z ∈ frontier Ω, C⁻¹ ≤ infDist z (seeds τ) ∧
    ∀ n, C⁻¹ ≤ dist z (knotPoint τ β n)

def BoundedLogSpectrum (H : Mat Bool) (X : ℝ) := ∃ r, Receipt H r ∧ ∀ i, |r i| ≤ X

class Envelope : Prop where
  /-- Existence of shifts. -/
  offset : ∃ β, (2:ℝ) • β ∉ range inc

  bad (τ v) : Z τ v ∈ seeds τ ↔ (2:ℝ) • v ∈ range inc
  clean {τ z} (m : z ∉ seeds τ) :
    theta τ z ≠ 0 ∧ 0 < infDist z (seeds τ) ∧ ∀ (l : Level) (w : l.Half) p,
      IsUnit (l.old τ w p z)

  line (A : Mat Bool) (nz : A ≠ 0) (zero : A.det = 0) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) = 1

  relative_det (τ β) (l : Level) (w : l.Half) {p} (hp : p ≠ 0) (δ) :
    let f z := shell τ z / theta τ z ^ 4
    (l.relative τ β w p δ).det = f (Z τ β + δ) / f (Z τ β)

  /-- At the lattice origin there is a pole; at half
  a real period the determinant vanishes. -/
  snags (τ) (l : Level) (w : l.Half) {p} (hp : p ≠ 0) :
    let H := l.old τ w p
    (∃ i j, Tendsto (fun z => ‖H z i j‖) (𝓝[≠] 0) atTop) ∧
    AnalyticAt ℂ H (1/2) ∧ (H (1/2)).det = 0

  nonempty (l : Level) (hn : 1 < l.N) : ∃ p : l.A, p ≠ 0

  /-- Simultaneous voyages with preferred common outer truncation.
  The holomorphic disk at grid digit zero reaches both snags at large levels. -/
  crossing (K : Set ℍ) (hK : IsCompact K)
      (B : Set (Plane ℝ)) (hB : IsCompact B) (hβ : ∀ β ∈ B, (2:ℝ) • β ∉ range inc) :
    ∃ C, 1 ≤ C ∧
    ∀ᶠ k in atTop, ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ β ∈ B,
      ∃ Ω, Floe τ β Ω C R ∧
      ∀ (l : Level) (b : Frame),
        Truncation τ β k R (l.starts b τ) Ω ∧
        ∃ v : Voyage τ β k R (l.starts b τ),
          (∀ f, v.outer f = Ω) ∧
          (∀ f, (l.starts b τ f ∈ sound τ β k Ω →
                    ChartDisk (sound τ β k Ω) (l.starts b τ f) (fun z => v.ship z f)) ∧
                 (l.starts b τ f ∉ sound τ β k Ω →
                    ∀ z, v.ship z f = l.starts b τ f)) ∧
          (C ≤ l.M → l.starts b τ 0 ∈ sound τ β k Ω ∧
            (∃ z ∈ 𝔻, v.ship z 0 = 0) ∧ ∃ z ∈ 𝔻, v.ship z 0 = 1/2)

  starts (K : Set ℍ) (hK : IsCompact K) :
    ∃ B, 1 ≤ B ∧ ∀ τ ∈ K, ∀ (l : Level) (b f) (k : ℝ),
      1 ≤ k → ‖l.starts b τ f‖ ≤ B * Real.sqrt k

  taylor {l : Level} {τ β w C} (hc : 1 ≤ C) (f : l.Fringe τ β w C) (p) (n : ℕ) :
    ‖iteratedDeriv n (f.m p) 0‖ ≤ n.factorial * C / (C⁻¹/2)^n ∧
    DifferentiableOn ℂ (l.relative τ β w p) (ball 0 C⁻¹) ∧
    ∀ z ∈ ball 0 C⁻¹, ‖l.relative τ β w p z‖ ≤ C^2

  safe (K : Set ℍ) (hK : IsCompact K)
      (B : Set (Plane ℝ)) (hB : IsCompact B) (hβ : ∀ β ∈ B, (2:ℝ) • β ∉ range inc) :
    ∃ δ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ τ ∈ K, ∀ β ∈ B, ∀ n z,
      dist z (knotPoint τ β n) ≤ holeRadius 2 k → δ ≤ infDist z (seeds τ)

  endgame {ι : Type} [Fintype ι] {τ β k R} {x : ι → ℂ}
      (v : Voyage τ β k R x) (i : ι) :
    ∀ᵐ z ∂OAI.Analysis.Harmonic.circleMeasure, v.last z i ∈ frontier (v.outer i) ∨
      ∃ n, dist (v.last z i) (knotPoint τ β n) ≤ holeRadius 2 k

  /-- Quadratic growth of singular logs and failure price at fixed levels. -/
  bounds (K : Set ℍ) (hK : IsCompact K)
      (D : ℝ) (hD : 1 ≤ D) (l : Level) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C, 1 ≤ C ∧ ∀ τ ∈ K, ∀ (w : l.Half),
      (∀ p z, δ ≤ infDist z (seeds τ) → BoundedLogSpectrum (l.old τ w p z) (C * (1 + ‖z‖^2))) ∧
      ∀ {L F G}, Patch τ w D L F → Patched τ w L F G →
        (∀ p z, BoundedLogSpectrum (G p z) (C * (1 + ‖z‖^2))) ∧
        ∀ ζ B, (∀ f, ‖ζ f‖ ≤ B) → ∀ k, 1 ≤ k →
          l.Morph k 1 (C * (1 + B^2)) (l.slide 0) (l.basket G ζ)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
