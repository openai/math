module

public import OAI.NumberTheory.Transcendence.MixedTate.Kalman

/-! # Reading test and lower bound -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith MixedTate.Kalman Matrix
open Real (exp)

variable {b : Type} [Fintype b]

/-- Basic test data: the common hypotheses in rigidity and amplification arguments. -/
structure Admissible (s : ℕ) (K : IntermediateField ℚ ℂ)
    (B : ℝ) (f : b → qbar) (e : b → ℤ) : Prop where
  dim_le : Fintype.card b ^ 2 ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : b) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : b) : ‖e i‖ ≤ 2 ^ s

variable [DecidableEq b]

def reading (P : GL b ℂ) (f : b → qbar) (e : b → ℤ) : ℂ :=
  (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))

/-- A nonvanishing reading is not tinier than the precision. -/
def Lower (s : ℕ) (K : IntermediateField ℚ ℂ) (P : GL b ℂ) (B : ℝ) : Prop :=
  ∀ f e, Admissible s K B f e → reading P f e ≠ 0 →
    exp (-(precision s * B)) < ‖reading P f e‖

variable {s : ℕ} {K : IntermediateField ℚ ℂ}
variable {P : GL b ℂ} {B : ℝ} {f : b → qbar} {e : b → ℤ}

theorem admissible_of_test {p : Nat.Primes} {v : b → ℤ}
    (t : Test s p K P B f e v) : Admissible s K B f e :=
  { t with }

omit [DecidableEq b] in
theorem Admissible.mono (a : Admissible s K B f e)
    {B' : ℝ} (h : B ≤ B') : Admissible s K B' f e :=
  { a with
    height_ge := a.height_ge.trans h
    height_le := a.height_le.trans h }

/-- It suffices to exclude borderline examples at every height budget. -/
theorem lower_of_ne
    (ne : ∀ B' ≥ B, ∀ f e, Admissible s K B' f e →
      ‖reading P f e‖ ≠ exp (-(precision s * B'))) :
    Lower s K P B := by
  intro f e a h
  by_contra! hle
  have hx : 0 < ‖reading P f e‖ := norm_pos_iff.mpr h
  have hp : 0 < precision s := by rw [precision_def]; positivity
  let B' := -Real.log ‖reading P f e‖ / precision s
  have hb : B ≤ B' := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    simpa only [neg_neg] using neg_le_neg ((Real.log_le_iff_le_exp hx).mpr hle)
  apply ne B' hb f e (a.mono hb)
  rw [mul_comm]
  unfold B'
  rw [div_mul_cancel₀ _ hp.ne', neg_neg, Real.exp_log hx]

end OAI.NumberTheory.Transcendence.LoopD
