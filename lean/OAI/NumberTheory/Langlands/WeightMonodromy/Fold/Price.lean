module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Ink
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Quantitative interpolation output

Proxies for generic marks; sharp leakage estimate, thanks to the prefix
version of the pressure certificate. The constants are uniform (also
in the fields). Total units, log slope `s`, width `D`, order `w`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold

open Real

variable {V : Type} {n : V → ℝ} {R : AR n}
variable {d : Desk R} {K : GField} {p : Nat.Primes} {v : V}

/-- Raw gain at a parameter t against a generic indicator charge kF. -/
def gain (R : AR n) {X : R.C} (k : ℝ) (F : Sb (R.gen X)) (t : ℝ) (U : Sb (R.gen X)) : EReal :=
  R.d X U + ↑(k * rk (U ⊓ F) - t * rk U)

/-- HN condition. -/
def Optim (R : AR n) {X : R.C} (k : ℝ) (F : Sb (R.gen X)) (P : Score (Sb (R.gen X))) : Prop :=
  ∀ t U, gain R k F t U ≤ gain R k F t (P.ge t)

namespace Ink

/-- Common price parameter conditions. `c` is an absolute constant;
`r` is a log parameter; `m` bounds log complexity and log root discriminant. -/
structure Params (p : Nat.Primes) (c D w : ℝ) (J : Band K.G) (s r m : ℝ) : Prop where
  D_nonneg : 0 ≤ D
  w_pos : 0 < w
  short : J ≤ Band.Ico (s - 1 / 8) s
  large : c ≤ r
  anchor : log (p : ℕ) ≤ r
  width : D ≤ w * exp r
  cap : m ≤ exp r
  pieces : J.PiecesLE (exp m)
  root : log (NumberField.rootDiscr K) ≤ m

variable (i : Ink d K p)

/-- Height proxies for a band mark, also at widths too small to fit. -/
def Proxy (c : ℝ) : Prop :=
  ∀ D w J s r m, Params p c D w J s r m →
    ∃ U : Sb (R.gen (d.tile K p D)),
      (len R.G).sbDist U (i.mark D (J.profile w)) ≤ K.d * w * exp (-r) ∧
      -R.d _ U ≤ ↑(D * w * J.cost + c * K.d * w ^ 2 * exp s * (m + r ^ 8) : ℝ)

/-- Leakage into a profile fitting on the anchor prefix. -/
def Leakage (c : ℝ) (phase : PhaseData K.G) : Prop :=
  ∀ D w J s r m, Params p c D w J s r m →
  ∀ D', w * log (p : ℕ) ≤ D' → D' + c * w * (m + r) ≤ D →
  ∀ y : StepProfile K.G, J.profile w ⊓ y = ⊥ →
    (∀ a, phase.peak y a * log (p : ℕ) ≤ D') →
  ∀ k, 0 ≤ k → k ≤ w * exp s * exp r →
  ∀ P, Optim R k (i.mark D (J.profile w)) P →
    P.pair (.ind (i.mark D y)) ≤ D * w * J.cost + K.d * w ^ 2 * exp s * exp (-r)

end Ink
end OAI.NumberTheory.Langlands.WeightMonodromy.Fold
