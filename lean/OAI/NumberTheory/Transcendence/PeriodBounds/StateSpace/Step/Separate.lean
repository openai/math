module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Wrong
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross

/-!
# Separation when the prescribed tails change
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Wrong

variable [Digit] {A : Arena} {ι : Type} [Finite ι]

def wing (B : DigitBand ι) (j : ℤ) : Tail → DigitBand ι
  | .low => B.low (fun _ => j)
  | .high => B.high (fun _ => j)

def temp (t : Therm) : Tail → ℝ
  | .low => t.l
  | .high => t.u

lemma wide [Nonempty ι] (j : ℤ) (s : Tail) :
    Tendsto (fun n => width (Labels (wing (radial (ι := ι) n) j s))) atTop atTop := by
  have aux (J : ℕ → Region) (h : Tendsto (fun n => (J n).len) atTop atTop) :
      Tendsto (fun n => width (Labels ((J n).all ι))) atTop atTop := by
    simp only [width_all]
    exact ((tendsto_natCast_atTop_atTop.comp h).const_mul_atTop (by
      exact_mod_cast (Nat.card_pos (α := ι)))).atTop_mul_const
        (Real.log_pos (by exact_mod_cast Digit.prime.one_lt))
  cases s
  · refine aux (fun n => (Region.radius n).low j) (tendsto_atTop.2 fun k => ?_)
    filter_upwards [eventually_ge_atTop (k+j.natAbs)] with n hn
    simp [Region.len]; omega
  · refine aux (fun n => (Region.radius n).high j) (tendsto_atTop.2 fun k => ?_)
    filter_upwards [eventually_ge_atTop (k+j.natAbs)] with n hn
    simp [Region.len]; omega

lemma pay {B : DigitBand ι} {j : ℤ} {s : Tail}
    {t t' : Therm} {x : A (Labels B)} {ε} (h : B.Split t' s j x ε) :
    dist (temp t s) (temp t' s) * √(width (Labels (wing B j s))) ≤
      dist (B.step A t j) x + ε := by
  rw [← A.dist_anchor]
  cases s <;> obtain ⟨z,d⟩ := h <;>
    refine le_trans ?_ ((dist_triangle _ x _).trans (add_le_add le_rfl d)) <;>
    rw [DigitBand.step, DigitBand.steps, ← sq_le_sq₀ dist_nonneg dist_nonneg,
      DigitBand.Parts.splice, DigitBand.Parts.splice, dist_run, sq_pack]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma split {B : DigitBand ι} {j : ℤ} {t : Therm} {x : A (Labels B)} {ε}
    (s : Tail) (h : dist x (B.step A t j) ≤ ε) :
    B.Split t s j x ε := by cases s <;> exact ⟨_,h⟩

variable [AmbientFacts] [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma to_step {x : AmbientSpace A t ι} (hx : x.Lives) (j : ℤ) (n : ℕ) :
    dist (x.rho n) ((radial n).step A t j) ≤ dist x (step A t ι j) := by
  rw [← restrict_step]; exact dist_restrict _ hx (step_lives _)

def mono (s : ℝ) : Therm := ⟨s,s,le_rfl⟩

lemma rho_mono (s : ℝ) (n : ℕ) :
    (step A (mono s) ι 0).rho n = A.anchor _ s := by
  rw [rho, restrict_step, DigitBand.step, DigitBand.steps]; exact DigitBand.Parts.splice_anchor _ s

variable [Nonempty ι]

lemma mismatch {x : AmbientSpace A t ι} (hx : x.Lives) {s : Tail}
    {t' : Therm} (h : temp t s ≠ temp t' s) (j : ℤ) (ε : ℝ) :
    ∀ᶠ n in atTop, ¬ (radial n).Split t' s j (x.rho n) ε := by
  have h := (Real.tendsto_sqrt_atTop.comp (wide (ι := ι) j s)).const_mul_atTop
    (dist_pos.mpr h)
  filter_upwards [h.eventually (eventually_gt_atTop (dist x (step A t ι j) + ε))]
    with n hn using fun g =>
      hn.not_ge ((pay g).trans (add_le_add (by rw [dist_comm]; exact to_step hx j n) le_rfl))

lemma wrong_tail {t' : Therm} (h : t.l ≠ t'.l ∧ t.u ≠ t'.u)
      {x : AmbientSpace A t ι} (hx : x.Lives) (side : Tail) (j : ℤ) (ε : ℝ) :
    ∀ᶠ n in atTop, ¬ (radial n).Split t' side j (x.rho n) ε := by
  exact mismatch hx (by cases side; exact h.1; exact h.2) j ε

lemma dist_separates {t' : Therm} (h : t ≠ t')
      {x : AmbientSpace A t ι} (hx : x.Lives) {y : AmbientSpace A t' ι} (hy : y.Lives) :
    Tendsto (fun n => dist (x.rho n) (y.rho n)) atTop atTop := by
  obtain ⟨s,k⟩ : ∃ s, temp t s ≠ temp t' s := by
    by_contra! H
    exact h (Therm.ext (H .low) (H .high))
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [mismatch hx k 0 (b + dist y (step A t' ι 0))] with n hn
  exact le_of_not_gt fun hb => hn (split _ ((dist_triangle _ (y.rho n) _).trans
    (add_le_add hb.le (to_step hy 0 n))))

lemma anchor_separates {s : ℝ} (hl : t.l < s) (_hu : s < t.u)
      {x : AmbientSpace A t ι} (hx : x.Lives) :
    Tendsto (fun n => dist (x.rho n) (A.anchor _ s)) atTop atTop := by
  have h : t ≠ mono s := fun e => hl.ne (congrArg Therm.l e)
  simpa only [rho_mono] using dist_separates h hx (step_lives 0)

lemma anchor_no_tails {s : ℝ} (hl : t.l < s) (hu : s < t.u)
      (a : Bond) (side : Tail) (j : ℤ) :
    ¬ ∀ B : DigitBand ι, B.Tails t a side j (A.anchor _ s) := by
  intro g
  obtain ⟨n,k⟩ := (wrong_tail (t := mono s) (t' := t) ⟨hl.ne',hu.ne⟩
    (step_lives (A := A) (ι := ι) 0) side (side.cut j a.delay) (a.fee a.delay)).exists
  rw [rho_mono] at k
  exact k (g _ _ le_rfl)

end Wrong

theorem SeparateLaw.of_prerequisites [AmbientFacts] : SeparateLaw where
  dist_separates := Wrong.dist_separates
  anchor_separates := Wrong.anchor_separates
  anchor_no_tails := Wrong.anchor_no_tails

theorem TailMismatchLaw.of_prerequisites [AmbientFacts] : TailMismatchLaw where
  wrong_tail := Wrong.wrong_tail

end OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace
