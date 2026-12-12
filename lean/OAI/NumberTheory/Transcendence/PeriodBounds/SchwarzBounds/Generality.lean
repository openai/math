module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Supplementary scope for VHS connection and Schwarz

* Explicit complete Poincaré formulas; pullback phrased even with
  "holomorphic" defined entirely via *local* lifts.
* Connection decomposition also on a base of higher dimension.
  A change rule (for interpretation).

Credits as in `Gauge` and throughout the project.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

namespace High

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]

def form (g : E → GL n ℂ) (x v : E) : Mat n :=
  (g x)⁻¹.val * fderiv ℝ (fun y => (g y).val) x v

def core (p : n → ℤ) (g : E → GL n ℂ) (x v : E) : Mat n :=
  shiftPart p p 0 (form g x v)

def off (p : n → ℤ) (g : E → GL n ℂ) (x v : E) : Mat n :=
  shiftPart p p (-1) (form g x v)

def Here (B : Pairing n) (F : E → Filtration n) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, B.Positive (F y) ∧ Horizontal F y

def Ready (B : Pairing n) (F : E → Filtration n) (p : n → ℤ) (g : E → GL n ℂ)
    (x : E) : Prop :=
  (∀ᶠ y in 𝓝 x, IteratedPeriods.PolarizedFlagFrame B (F y) p (g y).val) ∧
  ContDiffAt ℝ 2 (fun y => (g y).val) x

structure Decomposition (p : n → ℤ) (g : E → GL n ℂ) (x : E) : Prop where
  skew (v) : star (core p g x v) = -core p g x v
  type (z : ℂ) (v) : off p g x (z • v) = z • off p g x v
  eqn (v) : form g x v = core p g x v + (off p g x v + star (off p g x v))

/-- Identity for transitions: `u` maps g to h coordinates. -/
def Agreement (p : n → ℤ) (g : E → GL n ℂ) (q : n → ℤ) (h : D → GL n ℂ)
    (φ : E → D) (M : GL n ℂ) (x : E) : Prop :=
  let u := fun y => ((h (φ y))⁻¹ * (M * g y)).val
  ShiftHomog q p 0 (u x) ∧ star (u x) * u x = 1 ∧
  ∀ v,
    let w := fderiv ℝ φ x v
    off q h (φ x) w * u x = u x * off p g x v ∧
    fderiv ℝ u x v + core q h (φ x) w * u x = u x * core p g x v

structure Claim : Prop where
  ready {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n} {F : E → Filtration n} {x : E} :
    Here B F x → ∃ p g, Ready B F p g x
  shows {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n} {F : E → Filtration n} {x : E}
      {p g} :
    Here B F x → Ready B F p g x → Decomposition p g x
  agrees {E D : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup D] [NormedSpace ℂ D]
      {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n}
      {F : E → Filtration n} {G : D → Filtration n}
      {φ : E → D} {x} {M : GL n ℂ} {p g q h} :
    AnalyticAt ℂ φ x → B.Isom M.val → (∀ᶠ y in 𝓝 x, push M.val (F y) = G (φ y)) →
    Ready B F p g x → Ready B G q h (φ x) → Agreement p g q h φ M x

end High

namespace Broad

inductive DiskKind where | round | punctured

def domain : DiskKind → Set ℂ
  | .round => Metric.ball 0 1
  | .punctured => (Metric.ball 0 1) \ {0}

def weight : DiskKind → ℂ → ℝ
  | .round, z => 2 / (1 - ‖z‖^2)
  | .punctured, z => 1 / (‖z‖ * (-Real.log ‖z‖))

def LocalEstimate (B : Pairing n) (F : ℂ → Filtration n) (z : ℂ) (k : DiskKind) (C : ℝ) :
    Prop :=
  Regular B F z ∧
    ∀ p g, Ortho B F p g z →
    ∀ v, ‖theta p g z v‖ + ‖psi p g z v‖ ≤ C * (weight k z * ‖v‖)

variable {X : Type}

structure At (π : ℂ → X) (f : ℂ → X) (z : ℂ) (φ : ℂ → ℂ) : Prop where
  hol : AnalyticAt ℂ φ z
  image : φ z ∈ domain .round
  eq : π ∘ φ =ᶠ[𝓝 z] f

/-- Holomorphic map f of the specified disk,
in the charts from π. -/
def Maps [TopologicalSpace X] (π : ℂ → X) (k : DiskKind) (f : ℂ → X) : Prop :=
  ContinuousOn f (domain k) ∧
  ∀ z ∈ domain k, ∀ w ∈ domain .round, π w = f z →
    ∃ φ, At π f z φ ∧ φ z = w

structure Estimate (B : Pairing n) (F : ℂ → Filtration n) (C : ℝ) : Prop where
  upstairs (z) (hz : z ∈ domain .round) : LocalEstimate B F z .round C
  pulled {X : Type} [TopologicalSpace X] {π : ℂ → X}
      (cover : IsCoveringMap ((domain .round).domRestrict π))
      {k} {f} (hf : Maps π k f) {z} (hz : z ∈ domain k)
      {φ} (ha : At π f z φ) :
    LocalEstimate B (F ∘ φ) z k C

def Claim : Prop :=
  ∀ d, ∃ C > 0, ∀ (n : Type) [DecidableEq n] [Fintype n], Fintype.card n ≤ d →
    ∀ (B : Pairing n) (F : ℂ → Filtration n), Disk B F → Estimate B F C

end Broad

open OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing

lemma alignment {B : Pairing n} {F : Filtration n} {p q : n → ℤ} {g h : GL n ℂ}
    (hg : IteratedPeriods.PolarizedFlagFrame B F p g.val) (hh : IteratedPeriods.PolarizedFlagFrame B F q h.val) :
    ShiftHomog p q 0 (g⁻¹ * h).val ∧ star (g⁻¹ * h).val * (g⁻¹ * h).val = 1 := by
  let u := (g⁻¹ * h).val
  have e : g.val * u = h.val := congrArg Units.val (mul_inv_cancel_left g h)
  constructor
  · intro i j ne
    have c (r : ℤ) :
        diagonal (fun i => if r ≤ p i then 1 else 0) * u =
          u * diagonal (fun j => if r ≤ q j then 1 else 0) := by
      apply g.isUnit.mul_right_inj.mp
      rw [← mul_assoc, ← OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.P_columns hg.positive hg.grade, mul_assoc, e,
          OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.P_columns hh.positive hh.grade, ← mul_assoc, e]
    have c' (r) := congrArg (fun m : Mat n => m i j) (c r)
    change u i j = 0
    rcases (sub_ne_zero.mp ne).lt_or_gt with l | l
    · simpa [l.not_ge] using (c' (q j)).symm
    · simpa [l.not_ge] using c' (p i)
  · have m := hh.metric
    rw [←e, conjTranspose_mul, mul_assoc, mul_assoc,
      ← mul_assoc g.valᴴ, ← mul_assoc (g.valᴴ * _), hg.metric, one_mul] at m
    exact m

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
