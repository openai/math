module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Local price: baseline removal API

The passive plate scores are (P, R, Y). Different bundles may use *different* plates
and measures, but the P-score (translation along a full-line baseline in every tile) is
common. Given submodular cost per root, with behavior known relative to scalar functions,
and Y close to P+R, this API transfers a bound for Y-seeds to a bound for R.
Paper 8 F8–9.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline

/-- Score space (P, R, Y). -/
abbrev Scores := ℝ × ℝ × ℝ

/-- Widths indexed by a finite set of bundles. -/
abbrev Width (B : Type) := B → Scores → ℝ

variable {B : Type}

/-- Plate widths in the interval [0,c]. -/
structure Admissible (c : ℝ) (w : Width B) : Prop where
  meas : ∀ i, Measurable (w i)
  range : ∀ i s, w i s ∈ Set.Icc 0 c
  mono : ∀ i p r, Monotone (fun y ↦ w i (p,r,y))

/-- Clipped Y-score plus shift (clipping last). -/
def seed (c a : ℝ) : Width B :=
  fun _ s ↦ max 0 (min c (a + s.2.2))

/-- Target widths: shift plus function (approximately clip) of raw R-score. -/
def target (f : ℝ → ℝ) (t : ℝ) : Width B :=
  fun _ s ↦ t + f s.2.1

/-- Shifts on a mesh indexed by 0 ≤ k < N. -/
def shift (T : ℝ) (N k : ℕ) : ℝ := T + k * (T/N)

/--
Laws for the cost `b`. `c` is the permitted width cap; `μ` plate score law;
`χ` the contact coefficient for one bundle versus its complement.
-/
structure Laws (c : ℝ) (μ : B → Measure Scores) (χ : B → ℝ) (b : Width B → ℝ) :
    Prop where
  prob : ∀ i, IsProbabilityMeasure (μ i)
  nonneg : ∀ i, 0 ≤ χ i
  submodular : ∀ ⦃u v⦄, Admissible c u → Admissible c v →
    b (u ⊓ v) + b (u ⊔ v) ≤ b u + b v
  common : ∀ f : ℝ → ℝ, Measurable f → (∀ p, f p ∈ Set.Icc 0 c) →
    b (fun _ s ↦ f s.1) = 0
  single : ∀ ⦃u⦄, Admissible c u → ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) c,
    (∀ j, j ≠ i → ∀ s, u j s = t) → b u = χ i * ∫ s, (u i s - t)^2 ∂(μ i)

/-- Needed moment bounds on the scores. -/
structure Close (M η : ℝ) (μ : Measure Scores) : Prop where
  moment_int : Integrable (fun s ↦ s.1^2) μ
  error_int : Integrable (fun s ↦ |s.1 + s.2.1 - s.2.2|) μ
  moment_le : ∫ s, s.1^2 ∂μ ≤ M
  error_le : ∫ s, |s.1 + s.2.1 - s.2.2| ∂μ ≤ η

/--
Baseline removal: choose tolerance after the uniform outside-contact bound and clip
radius, **before** the moment bound received with large digit replication. If the cost is
bounded by D on seeds then for large shifts it is bounded in mesh average by D+ε on targets.
-/
def Claim : Prop :=
  ∀ R H D ε : ℝ, 0 < R → 0 ≤ H → 0 ≤ D → 0 < ε →
  ∃ η : ℝ, 0 < η ∧
  ∀ M : ℝ, 0 ≤ M →
  ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, 0 < N → T/N ≤ η →
  ∀ (B : Type) [Fintype B] (μ : B → Measure Scores) (χ : B → ℝ) (b : Width B → ℝ),
    Laws (3*T) μ χ b → (∑ i, χ i) ≤ H → (∀ i, Close M η (μ i)) →
    (∀ a ∈ Set.Icc (T/2) (5*T/2), b (seed (3*T) a) ≤ D) →
    ∀ f : ℝ → ℝ, Measurable f → (∀ x, |f x| ≤ R) →
    (∀ x, |f x - max (-R) (min R x)| ≤ η) →
    (∑ k ∈ Finset.range N, b (target f (shift T N k))) ≤ N * (D + ε)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline
