module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Basic
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.ShapePrice
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Seed interface

`Seed.Results` gathers the seed properties needed by the descent:

* Entry size and support bounds;
* an initial-stage copy-label degradation (§i9; here a true
  degeneration to the target, i.e., approximation as closely
  as desired, thanks to intervention in staging the clocks);
* price savings when polynomial dependence is trimmed to a few
  heavy lanes (§i10).

The assertions are for individual resources, before taking joint
products with other spectators, and before external local maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Filter Pace Shape
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ}

/-- Height & support bounds, also for a trimmed scalar register. -/
structure Controlled (p : Pace L) {I : Type} (t : I → MvPolynomial (Vars L) ℂ) : Prop where
  norm (z) : ‖t z‖ ≤ Real.exp p.light
  integer (z) : t z ∈ (MvPolynomial.map (Int.castRingHom ℂ)).range
  mass (z) (d) : d ∈ (t z).support →
    ∑ l, ∑ i, (p.w i : ℝ) * d (l, i) ≤ (m L : ℝ)^2 * p.N

structure Works (p : Pace L) (d : Type) [Fintype d] : Prop where
  bundle (b : Bundle) (hb : b.Small p) :
    Passive L (b.tensor p d) p.light (b.shape p d).gather
  bundleStart (b : Bundle) (hb : b.Small p) :
    Starts L (b.tensor p d) p.light ((L : ℝ)^10)
  card (s : ℕ) (hs : s ≤ depth L) :
    (Fintype.card (scalarShape p s).Idx : ℝ) ≤ Real.exp p.light
  controlled (s : ℕ) (hs : s ≤ depth L) :
    Controlled p (scalar p s)
  scalarStart :
    ∃ x, Starts L (MvPolynomial.eval x ∘ scalar p 0) p.light (0.60 * R L)
  finish (s : ℕ) (hs : s ≤ depth L) (heavy : Finset (Lane L)) (hh : heavy.card ≤ L^3) :
    ∃ trim : (scalarShape p s).Idx → MvPolynomial (Vars L) ℂ, Controlled p trim ∧
      (∀ z β, β ∈ (scalar p s z - trim z).support →
        lam L * p.N ≤ ∑ l ∈ heavyᶜ, ∑ i, (p.w i : ℝ) * β (l, i)) ∧
      (∀ x, Price L (MvPolynomial.eval x ∘ trim)
        ((scalarShape p s).gather - 0.85 * R L))

class Results : Prop where
  works (d : Type) [Fintype d] :
    ∀ᶠ L : ℕ in atTop, ∀ᶠ p in fast L, Works p d

theorem scalarShape_gather (p : Pace L) (s : ℕ) :
    (scalarShape p s).gather = (scalarShape p 0).gather :=
  rfl

theorem eval_scalar (p : Pace L) (s : ℕ) (x : Vars L → ℂ) (z) :
    MvPolynomial.eval x (scalar p s z) = scalarAt p s x z := by
  rw [scalar, map_scalarAt]
  simp [Function.comp_def]

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
