module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.StepGrading
import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Blocks
import OAI.NumberTheory.Transcendence.Schanuel.Register.Windows

/-!
# Arrows above or below a step
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter LimitState
open scoped Alphabet

namespace Register

variable {ι α β : Type} {M : DigitScale ι} {n a b : ι → ℕ}
  [Finite α] [Finite β] [StateSpace.Facts] [DigitScale.Facts]

variable {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
  {g : Matrix β α (MovingFlags.UltraGerm M.U ℂ)}

lemma split_step (M : DigitScale ι) (α : Type) [Finite α] (e : n = a+b) :
    relabel (bitsChart α e) (step M.toScaledFamily n α a) = pack (anchor _ _ 0) (anchor _ _ 1) :=
  step_split M α (congrFun e)

open DigitPhase.Blocks

private lemma map_block_step (e : n = a+b) (hg : M.Small g) :
    Map (B := M.toScaledFamily)
      (fun i p => bitsChart α e i (q n g i ((bitsChart β e i).symm p)))
      (pack (anchor _ _ 0) (anchor _ _ 1)) (pack (anchor _ _ 0) (anchor _ _ 1)) := by
  rw [← split_step M α e, ← split_step M β e,
    ← map_in_coordinates (qIso_bitsChart ..) (qIso_bitsChart ..)]
  exact arrow_step_self M n a hg

lemma arrow_low_iff (ha : a ≤ n) (hg : M.Small g)
    (hx : x.Band 0 1) (hy : y.Band 0 1)
    (hx' : step _ _ _ a ≤ x) (hy' : step _ _ _ a ≤ y) :
    Arrow g x y ↔ Arrow g (lowBits a x) (lowBits a y) := by
  have e := eq_add_sub_bits ha
  rw [Arrow, map_in_coordinates (qIso_bitsChart M β e) (qIso_bitsChart M α e),
    split_above e hx hx', split_above e hy hy', map_above_iff (map_block_step e hg)
      (hy.lowBits ha).lower (hx.lowBits ha).upper, Arrow]
  apply map_near (.of_eventually (.of_forall ?_))
  intro i p
  rw [bitsChart, bitsChart, ComplexDigits.chart_symm_low_place, ComplexDigits.chart_fst, ← ComplexDigits.cut_zero_eq_low (ha i),
    q_cut_place _ _ (by simpa using ha i)]

lemma arrow_high_iff (e : n = a+b) (hg : M.Small g)
    (hx : x.Band 0 1) (hy : y.Band 0 1)
    (hx' : x ≤ step _ _ _ a) (hy' : y ≤ step _ _ _ a) :
    Arrow g x y ↔ Arrow g (highBits b x) (highBits b y) := by
  have hb : b ≤ n := by rw [e]; exact le_add_self
  rw [Arrow, map_in_coordinates (qIso_bitsChart M β e) (qIso_bitsChart M α e),
    split_below e hx hx', split_below e hy hy', map_below_iff (map_block_step e hg)
      (hy.highBits hb).lower (hx.highBits hb).upper, Arrow]
  apply map_near (.of_eventually (.of_forall ?_))
  intro i p
  rw [bitsChart, bitsChart, ComplexDigits.chart_incl, ← ComplexDigits.place_eq_high (congrFun e i)]
  exact q_cut_place _ _ (congrFun e i).ge _

lemma length_above_step (ha : a ≤ n) (hx : x.Band 0 1) (hx' : step _ _ _ a ≤ x) :
    (lowBits a x).length = x.length - (step M.toScaledFamily n α a).length := by
  have e := eq_add_sub_bits ha
  rw [← length_bits e x, highBits_above e hx hx', length_step, length_anchor, map_one, one_mul]
  exact (add_sub_cancel_right ..).symm

end Register

end OAI.NumberTheory.Transcendence.Schanuel
