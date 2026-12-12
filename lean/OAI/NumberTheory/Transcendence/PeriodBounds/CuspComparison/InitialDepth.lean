module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LinearQueries
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjection

/-! # Seed states at logarithmic cost

The depth-R absolute band `dark` is enough to specify v. It lives
canonically also on every larger band, via growing (`StateSpace.rawOn`),
and in the ambient pad. Statements for the phase test use actual
fractional labels (even on those larger bands).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace

variable {ι : Type} [Fintype ι] {A : Arena}

def depth (k : ℝ) : ℕ := ⌈4*k⌉₊

abbrev dark (ι : Type) (k : ℝ) : DigitBand ι := (Region.dark (depth k)).all ι

abbrev DepthState (A : Arena) (ι : Type) (k : ℝ) :=
  A (Labels (dark ι k))

variable (m : Meter A) (t : Therm) (k : ℝ)

/-- The two upper bounds in the attainment criterion, with joint error allowance C. -/
structure Ticket {B : DigitBand ι} (v : A (Labels B)) (C : ℝ) : Prop where
  length : B.len t v ≤ t.width * Real.log k + C
  sq : dist v (B.step A t 0) ^ 2 ≤ t.width^2 * Real.log k + C

/-- Weak attainment input. It suffices to bound fees (at the upper temperature)
at frequency bound 2, and even on just one extension band per list. -/
structure Seed (q : Query ι) (v : DepthState A ι k) (C : ℝ) : Prop where
  heats : Heats t v
  ticket : Ticket t k v C
  asks : ∀ (Q : Type) [Alphabet Q] (w : Q → ℂ), EvenList w → (∀ i, ‖w i‖ ≤ 2) →
    ∃ B, dark ι k ≤ B ∧ m.fee t.u (rawOn t v B) (tone (ask q) w) ≤ C

/-- Explicit full attainment bounds on every band (still at depth = ⌈4k⌉
as regards provenance of the seed). `b d` handles the lists of second
moment at most d. Increasing it at each d is harmless. -/
structure Kindle (q : Query ι) (v : DepthState A ι k) (C : ℝ) (b : ℝ → ℝ) :
    Prop extends Seed m t k q v C where
  on_dark : Lower t.l v ∧ ∀ d, m.Calm t.u v (ask q) d (b d)
  full (B : DigitBand ι) (le : dark ι k ≤ B) :
    Lower t.l (rawOn t v B) ∧ Ticket t k (rawOn t v B) C ∧
      ∀ d, m.Calm t.u (rawOn t v B) (ask q) d (b d)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
