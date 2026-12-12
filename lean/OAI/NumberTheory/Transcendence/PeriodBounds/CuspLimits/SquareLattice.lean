/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalBounds

/-!
# Square lattice units
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
open ThetaGates
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic

def nodeAt (k : ℝ) (j : Plane ℤ) : ℂ :=
  knotPoint UpperHalfPlane.I 0 j / (√k : ℝ)

def AtQuery (k : ℝ) (x : ℂ) (f : ℂ → ℂ) (b : Circle → ℂ)
    (s : Set Circle) (j : Circle → Plane ℤ) : Prop :=
  let d (y : ℂ) := y / (√k : ℝ)
  let g := d ∘ f
  let a := d ∘ b
  g 0 = x ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
  (∀ᵐ ζ ∂circleMeasure, Radial g ζ (a ζ)) ∧
  (∀ ζ ∈ s, dist (a ζ) (nodeAt k (j ζ)) ≤ Real.exp (-2*k) / √k ∧
    Real.exp (-2*k) / √k ≤ Real.exp (-2*k)) ∧
  (∀ ζ, √k * dist (a ζ) x = dist (b ζ) ((√k:ℝ) * x))

structure LatticeScaling : Prop where
  bound {x : ℂ} {B : ℝ} (k : ℝ) : ‖x‖ ≤ B → ‖(√k:ℝ)*x‖ ≤ B*√k
  gap {k : ℝ} (hk : 1 ≤ k) :
    0 < 1 / √k ∧
    2 * (Real.exp (-2*k) / √k) < 1 / √k ∧
    ∀ (i j : Plane ℤ), i ≠ j → 1 / √k ≤ dist (nodeAt k i) (nodeAt k j)
  truncated {X : Type} [Fintype X] {k R : ℝ} (hk : 1 ≤ k) {x : X → ℂ}
    (v : RoundTrip k R (fun i => (√k:ℝ)* x i)) (i : X) :
    AtQuery k (x i) (fun z => v.ship z i) (fun ζ => v.last ζ i)
      v.hit (fun ζ => v.knot ζ i)
  adrift {k : ℝ} (hk : 1 ≤ k) {x : ℂ} {f : ℂ → ℂ} {b : Circle → ℂ}
    {j : Circle → Plane ℤ}
    (center : f 0 = (√k:ℝ)* x) (hol : DifferentiableOn ℂ f (Metric.ball 0 1))
    (rad : ∀ᵐ ζ ∂circleMeasure, Radial f ζ (b ζ))
    (endgame : ∀ ζ, dist (b ζ) (knotPoint UpperHalfPlane.I 0 (j ζ)) ≤ holeRadius 2 k) :
    AtQuery k x f b Set.univ j

/-- Small parameter available in Broadcast. -/
lemma shrinkBudget (w : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ δ * w ≤ 1 :=
  ⟨min ε (max 1 w)⁻¹, by positivity, min_le_left .., by
    refine le_trans (mul_le_mul_of_nonneg_left (le_max_right 1 w) (by positivity)) ?_
    rw [← le_div_iff₀ (by positivity), one_div]
    exact min_le_right ..⟩

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
