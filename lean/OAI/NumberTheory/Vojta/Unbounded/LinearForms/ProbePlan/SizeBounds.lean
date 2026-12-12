module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Format
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.ABC.Rational.ProbesDimensions

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open Real Filter OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Rational.Probes

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [Fintype β] [Fintype σ]

/-- Polynomial growth and aspect ratio bound. -/
structure Dimensions (T J growth : ℕ) (ratio : ℝ) : Prop where
  row : card (F.Row T J) ≤ T ^ growth
  col : card (Mon σ J) ≤ T ^ growth
  aspect : log (card (F.Row T J)) ≤ ratio + log (card (Mon σ J))

lemma dimensions [Nonempty β] {ρ : ℝ} (hp : 0 < ρ) (he : ρ ≤ 1) :
    ∃ (growth : ℕ) (ratio : ℝ), ∀ᶠ T : ℕ in atTop,
      F.Dimensions T ⌊ρ * T⌋₊ growth ratio := by
  obtain ⟨M, hM⟩ := exists_nat_ge (((k + 1 + 1 : ℕ) : ℝ) / ρ)
  have hm : 0 < M := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hM)
  let R := card β * M ^ card σ
  have hR : 0 < R := Nat.mul_pos (Fintype.card_pos) (pow_pos hm _)
  refine ⟨2 * card σ + 1, log R, ?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 2] with T hTR ht
  let J := ⌊ρ * T⌋₊
  have hJ : (k + 1) * T + 1 ≤ M * (J + 1) := by
    refine (show _ ≤ (k + 1 + 1) * T from by rw [add_mul (k+1) 1, one_mul]; omega).trans ?_
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_mul M, Nat.cast_add J, Nat.cast_one]
    linear_combination (T : ℝ) * ((div_le_iff₀ hp).mp hM)
      + (M : ℝ) * (Nat.lt_floor_add_one (ρ * T)).le

  have ratio : card (F.Row T J) ≤ R * card (Mon σ J) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _j : β, M ^ card σ * card (Mon σ J) :=
        Finset.sum_le_sum fun j _ =>
          compare_card _ hm ((Nat.add_le_add_right (Nat.sub_le ..) 1).trans hJ)
      _ = _ := by simp [R, mul_assoc]
  have rough : R * card (Mon σ J) ≤ T ^ (2 * card σ + 1) := by
    rw [pow_succ', pow_mul]
    refine Nat.mul_le_mul hTR ((Mon.card_le ..).trans (Nat.pow_le_pow_left ?_ _))
    have : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) he)
    nlinarith only [ht, this]
  constructor
  · exact ratio.trans rough
  · exact (Nat.le_mul_of_pos_left _ hR).trans rough
  · have : Nonempty (F.Row T J) := ⟨⟨Classical.ofNonempty, 0⟩⟩
    refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr ratio)).trans ?_
    rw [Nat.cast_mul, log_mul (by positivity) (Nat.cast_pos.mpr Fintype.card_pos).ne']

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
