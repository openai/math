module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Flexible
public import OAI.NumberTheory.Langlands.Lot

/-!
# How long is long enough?

For (unmixed) P4 pressure, criterion on durations so that single rectangle prefixes
remain flat in length throughout the desired widths.
Supplement to `Duration.Flexible`; see `FlatClosure`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open EN ArithmeticIntersections Arith Filter

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R) {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  (r : Station I l y) (A : Badges) (U : UFrame I)
  (W : I → ℝ) (d : I → Badge → ℝ)

/-- Prefix length of evaluated rectangle as fraction of nominal (width × mass). -/
def fraction (i : I) (X : r.poses A i) (w : ℝ) (e : (B.prime p).Eval) : ℝ :=
  gap (packet 0 ((B.prime p).sections.rep (rectangle f r A d i X) e) w) 0 /
    (r.quota ⊤ A i * w)

/-- All widths through W, all evaluations, tierwise uniform. -/
def Flat : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ i in U.f, ∀ X, r.Allows A n i X →
      ∀ w, 0 < w → w ≤ W i →
        ∀ e, |fraction f r A d i X w e - 1| < ε

/-- Minimal-witness test: existence of a fixed tier eventually having
(at least one) prefix not too long, at the single width W. -/
def WeakFlat : Prop :=
  ∃ n : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in U.f, ∃ X, r.Allows A n i X ∧ ∃ e, fraction f r A d i X (W i) e ≤ 1+ε

/-- Prefixes available in at least one tier to test durations. -/
def Active : Prop :=
  ∃ n : ℕ, ∀ᶠ i in U.f, ∃ X, r.Allows A n i X

/-- Conclusion of duration criterion for positive width and durations.
Without activity, `Flat` is vacuous and `WeakFlat` is impossible.
With activity, *both* tests exactly characterize flexibility. -/
structure FlatCriterion : Prop where
  flat : Flat f r A U W d ↔ (Active r A U → Flexible r A U W d)
  weak : WeakFlat f r A U W d ↔ Active r A U ∧ Flexible r A U W d

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
