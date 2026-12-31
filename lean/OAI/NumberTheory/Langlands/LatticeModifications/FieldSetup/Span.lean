module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Dial
public import OAI.NumberTheory.Langlands.Digit.Period
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A short range usable for auxiliary forecasts in every clock variant. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ClockData

private lemma amp {Leg : Type} {c : ClockData Leg} (t : c.Color) (w : c.Variant) (j : c.Jump) :
    ∃ s ∈ Set.Icc (1/2 : ℝ) (3/2), c.variantColor t w j = t j + Real.log s := by
  suffices hh : c.variantColor t w j = t j ∨
      ∃ b, c.variantColor t w j = t j + Real.log (c.wiggleScale t j b) by
    rcases hh with h|⟨b,h⟩
    · exact ⟨1, ⟨by norm_num, by norm_num⟩, by simpa⟩
    refine ⟨_,?_,h⟩
    have hl : 0 ≤ c.slack t j := by unfold slack; positivity
    have hu : c.slack t j ≤ 1/2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact max_le zero_le_one <| le_trans (min_le_left ..)
        (sub_le_self _ (Real.exp_pos _).le)
    unfold wiggleScale
    split <;> constructor <;> linarith
  unfold variantColor
  split
  · unfold wiggle
    split
    · subst j; exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · exact .inl rfl

private lemma margin : 3/2 ≤ Real.log 7 - Real.log (3/2) := by
  have e : Real.exp 1 ≤ 2.75 := by linarith [Real.exp_one_lt_d9]
  have h : (Real.exp 1)^3 ≤ (7/(3/2))^2 :=
    (pow_le_pow_left₀ (Real.exp_pos _).le e _).trans (by norm_num)
  have d := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_exp,
    Real.log_div (by norm_num) (by norm_num)] at d
  push_cast at d
  linarith

@[expose] public section

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

def AuxSpans (S : FieldSetup F) (p : Nat.Primes) (t : S.clock.Color) (i : S.clock.Aux) : Prop :=
  ∀ w j, S.clock.variantColor t w ⟨.inr i, j⟩ ∈ Set.Icc shutter (shutter + Digit.logP p)

theorem auxSpans (l : S.Scope p) {t : S.clock.Color} {i : S.clock.Aux}
    (h : ∀ j, t ⟨.inr i, j⟩ ∈ Set.Icc (-1/4) (1/2)) : S.AuxSpans p t i := by
  have hp : (7 : ℝ) ≤ p.val := by
    have h := l.large
    have : p.val ≠ 6 := fun he => (by decide : ¬ Nat.Prime 6) (he ▸ p.2)
    exact_mod_cast (by omega : 7 ≤ p.val)
  intro w j
  obtain ⟨s,⟨hs, hs'⟩,e⟩ := amp t w ⟨.inr i,j⟩
  rw [e]
  constructor
  · have d := Real.log_le_log (by norm_num) hs
    rw [one_div, Real.log_inv] at d
    unfold shutter
    linarith [(h j).1, Real.log_two_lt_d9]
  · unfold shutter Digit.logP
    linarith [(h j).2, margin, Real.log_le_log (by linarith) hs',
      Real.log_le_log (by norm_num) hp]

end

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
