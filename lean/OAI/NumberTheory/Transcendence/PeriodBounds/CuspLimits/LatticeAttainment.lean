/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.JointAttainment

/-!
# Also attaining with genuine a.e. lattice constraint

Rather than taking our boundary record from a truncated voyage
with arbitrarily small joint failure probability, we can use
holomorphic disks ending near knots almost everywhere.
Of course there's no longer any need to report a failure parameter ε.
We will explicitly specify which knots the disk ends near,
including a `Brief` pin, and take our boundary readings from that very record.

This clause further connects two aspects already covered separately
(following the mesh convention in EntropyReadingBounds and
the truncation convention used already in *Arithmetic estimates* §F6).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
open scoped OAI.NumberTheory.Transcendence.Schanuel Classical
open StateSpace ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation MeasureTheory
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic

section
variable {X : Type} [Fintype X]

def LatticeReading (k C : ℝ) (x : X → ℂ) (j : Circle → X → Plane ℤ) : Prop :=
  Measurable j ∧ Brief j k C ∧
  ∃ (f : ℂ → X → ℂ) (b : Circle → X → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = x ∧
    (∀ᵐ ζ ∂circleMeasure, Radial f ζ (b ζ)) ∧
    (∀ ζ i, dist (b ζ i) (knotPoint UpperHalfPlane.I 0 (j ζ i)) ≤ holeRadius 2 k) ∧
    (∀ i, Integrable (fun ζ => dist (b ζ i) (x i) ^ 2) circleMeasure) ∧
    (∀ i, (∫ ζ, dist (b ζ i) (x i) ^ 2 ∂circleMeasure) ≤ C * k) ∧
    (∀ r ∈ Set.Ioo (0:ℝ) 1, ∀ i,
      (∫ ζ : Circle, ‖f (r * (ζ:ℂ)) i‖ ^ 2 ∂circleMeasure) ≤ C * k)
end

/-- Untruncated disks, with inner control too. -/
def LatticeReadings : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ k : ℝ, 1 ≤ k →
    ∀ {X : Type} [Fintype X] (x : X → ℂ), (∀ i, ‖x i‖ ≤ B * √k) →
      ∃ j, LatticeReading k C x j

/-- Transfer: like Broadcast, without truncations. -/
def LatticeSeedBounds : Prop :=
  ∀ [Digit] {ι : Type} [Fintype ι] (t : Therm) (q : Query ι) (C : ℝ)
    (toll : ℝ → ℝ),
    ∃ D b, ∀ {k : ℝ}, 1 ≤ k →
      ∀ (j : Circle → Labels (dark ι k) → Plane ℤ), LatticeReading k C (sparkStart k q) j →
      ∀ (A : Arena) [A.FlagInterpolation] [A.Fold] (m : Meter A), m.Laws k toll →
        Kindle m t k q (ThetaGates.center (fun ζ => reading A t (j ζ))) D b

/-- As in Landing. False = truncated version; true = only specify radial limits. -/
def lakeTrace {Y : Type} [MetricSpace Y] (f : ℂ → Y) (b : Circle → Y) : Bool → Prop
  | false => Trace f b
  | true => ∀ᵐ ζ ∂circleMeasure, Radial f ζ (b ζ)

def lakefront [Digit] {ι : Type} [Fintype ι]
    (unbounded : Bool) (q : Query ι) {k : ℝ} (C : ℝ)
    (j : Circle → Labels (dark ι k) → Plane ℤ) (hit : Set Circle)
    (A : Arena) (t : Therm) : Prop :=
  Simple (fun ζ => reading A t (j ζ)) ∧
  ∀ (B : DigitBand ι) (e : dark ι k ≤ B),
    let knot ζ := DigitBand.focusHead e (j ζ)
    let entry ζ x := (knot ζ x).1
    Simple (fun ζ => reading A t (knot ζ)) ∧
    rawOn t (ThetaGates.center (fun ζ => reading A t (j ζ))) B =
      ThetaGates.center (fun ζ => reading A t (knot ζ)) ∧
    Brief entry k C ∧
    ∃ (f : ℂ → Labels B → ℂ) (b : Circle → Labels B → ℂ),
      lakeTrace f b unbounded ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      f 0 = ask q ∧
      (∀ ζ ∈ hit, ∀ x,
        dist (b ζ x) (knotPoint UpperHalfPlane.I 0 (entry ζ x) / (√k : ℝ)) ≤
        (‖q‖ + 1) * Real.exp (-k)) ∧
      ∀ x, Integrable (fun ζ => dist (b ζ x) (ask q x) ^ 2) circleMeasure ∧
        (∫ ζ, dist (b ζ x) (ask q x) ^ 2 ∂circleMeasure) ≤ C

/-- Landing result with the genuine a.e. disks even on larger ribbons. -/
def LatticeSeedEstimates : Prop :=
  ∀ [Digit] {ι : Type} [Fintype ι]
    {q : Query ι} {k C : ℝ} (_ : 1 ≤ k)
    (j : Circle → Labels (dark ι k) → Plane ℤ) (_ : LatticeReading k C (sparkStart k q) j)
    (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm),
    lakefront true q C j Set.univ A t

def lakeTrip [Digit] {ι κ : Type} [Fintype ι] [Fintype κ] {B : DigitBand ι}
    (unbounded : Bool) (A : Arena) (t : Therm) (C ε k : ℝ) (a : A (Labels B))
    (z : κ → Labels B → ℂ) : Prop :=
  match unbounded with
  | false => afloat A t C ε k a z
  | true => ∃ j, LatticeReading k C (fun jx : κ × Labels B => (√k : ℝ) * z jx.1 jx.2) j ∧
              let b ζ := reread A t.l t.u (docket (j ζ))
              Simple b ∧ a = ThetaGates.center b

def LatticeOptimumCriterion (unbounded : Bool) : Prop :=
  ∀ [Digit] {α : Type} {U : Filter α} {k : α → ℝ}
    {A : α → Arena} [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] {m : ∀ i, Meter (A i)} {toll}
    (t : Therm)
    {κ : Type} [Fintype κ] {ι : α → Type} [∀ i, Fintype (ι i)]
    {B : ∀ i, DigitBand (ι i)}
    {lead : ∀ i, κ ↪ ι i} {d : α → ℕ} {D : ℝ}
    {z : ∀ i, κ → Labels (B i) → ℂ},
  Tendsto k U atTop →
  (∀ᶠ i in U, (m i).Laws (k i) toll) →
  0 ≤ D →
  Like U k (fun i => (Digit.val:ℝ) ^ d i) →
  let nice i := 1 ≤ k i ∧ Blocks (lead i) (d i) D (z i)
  (∀ᶠ i in U, nice i) →
  ∃ C, ∀ {ε : α → ℝ}, (∀ i, 0 < ε i) →
  ∃ a : ∀ i, A i (Labels (B i)),
    (∀ i, Lower t.l (a i) ∧ lakeTrip unbounded (A i) t C (ε i) (max 1 (k i)) (a i)
      (if nice i then z i else 0)) ∧
    (∀ j, Pass U k id m t.u a (fun i => z i j)) ∧
    Tendsto (fun i => dist (a i) ((B i).step (A i) t 0)^2 / Real.log (k i))
      U (𝓝 ((Nat.card κ:ℝ) * t.width^2))

/-- Like Float, but with the genuine a.e. disks (ε binder now unused). -/
def LatticeOptima : Prop := LatticeOptimumCriterion true

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
