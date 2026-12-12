module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseTests
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Linear queries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

/-- One complex scalar uses two real wires. -/
abbrev Duo := Unit × Bool

variable {ι : Type}

abbrev Query (ι : Type) [Fintype ι] := (ι → ℝ) →L[ℝ] ℂ

/-- A coordinate query. -/
def coordQ [Fintype ι] (i : ι) : Query ι :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def reQ : Query Unit := coordQ ()

def pairQ (τ : ℂ) : Query Duo := coordQ ((), false) + τ • coordQ ((), true)

abbrev plusQ := pairQ Complex.I

abbrev minusQ := pairQ (-Complex.I)

/-- Vector of fractional parts of each label. -/
def fracVec {B : DigitBand ι} (x : Labels B) (i : ι) : ℝ := Int.fract (x.xy i)

variable [Fintype ι] {B : DigitBand ι}

/-- Ask a linear query on the fractional labels. -/
def ask (q : Query ι) (x : Labels B) : ℂ := q (fracVec x)

/-- Change of frame (for invertible g). -/
def frame [DecidableEq ι] (q : Query ι) (g : Matrix ι ι ℝ) : Query ι :=
  q.comp (Matrix.toLin' g⁻¹).toContinuousLinearMap

/-- Fee bound for even frequency lists bounded by d. -/
def Meter.Quiet {A : Arena} (m : Meter A) {X : Type} (u : ℝ) (a : A X) (z : X → ℂ)
    (d C : ℝ) : Prop :=
  ∀ (Q : Type) [Alphabet Q] (w : Q → ℂ),
    EvenList w → (∀ q, ‖w q‖ ≤ d) →
    m.fee u a (tone z w) ≤ C

/-- Fee bound even with only the second moment bounded by d. -/
def Meter.Calm {A : Arena} (m : Meter A) {X : Type} (u : ℝ) (a : A X) (z : X → ℂ)
    (d C : ℝ) : Prop :=
  ∀ (Q : Type) [Alphabet Q] (w : Q → ℂ),
    EvenList w → moment w ≤ d →
    m.fee u a (tone z w) ≤ C

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
