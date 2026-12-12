module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.StepArrow
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Register

/-!
# Appending the integer band
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

local notation "boundary" => step M.toScaledFamily (L + M.N) Unit L

local notation "qid" => qIso_bitsChart M Unit (Eq.refl (L + M.N))

omit [DigitPhase.DecodingBounds] in
theorem split_day : relabel (bitsChart Unit rfl) (W.day s L) =
    pack (W.bandTest s L) (anchor _ (fun i => ComplexDigits (M.N i) Unit) 1) :=
  relabel_symm_cancel (qid).symm _

omit [DigitPhase.DecodingBounds] in
theorem day_le {y : Register M.toScaledFamily (L + M.N) Unit}
    (hy : y.Band 0 1) (hy' : boundary ≤ y) :
    W.day s L ≤ y ↔ W.bandTest s L ≤ lowBits L y := by
  rw [← relabel_le_relabel qid, split_day, split_above rfl hy hy', pack_le_iff,
    and_iff_left le_rfl]

variable (hL : Broad M L)
include hL

theorem day_band : (W.day s L).Band 0 1 :=
  ((W.bandTest_band s hL).pack (band_anchor _ _ zero_le_one le_rfl)).relabel (qid).symm

theorem day_above : boundary ≤ W.day s L := by
  rw [← relabel_le_relabel qid, split_day, split_step]
  exact pack_mono (W.bandTest_band s hL).lower le_rfl

theorem day_low : lowBits L (W.day s L) = W.bandTest s L := by
  have h := split_above (show L + M.N = _ from rfl) (W.day_band s hL) (W.day_above s hL)
  rw [split_day, pack_inj] at h
  exact h.1.symm

theorem day_length : (W.day s L).length = (boundary).length + 1 := by
  rw [← sub_eq_iff_eq_add', ← length_above_step le_self_add (W.day_band s hL) (W.day_above s hL),
    W.day_low s hL, W.bandTest_length s hL]

theorem day_conj : conj (W.day s L) = W.day (!s) L := by
  symm
  apply eq_of_length_le
  · have h : boundary ≤ conj (W.day s L) := by
      rw [← conj_step]
      exact conj_mono (W.day_above s hL)
    rw [day_le _ _ (band_conj (W.day_band s hL)) h, lowBits_conj le_self_add,
      W.day_low s hL, W.bandTest_conj s hL]
  · rw [length_conj, W.day_length _ hL, W.day_length _ hL]

theorem day_inf : W.day true L ⊓ W.day false L = boundary := by
  rw [day, day, ← relabel_inf (qid).symm, ← pack_inf, W.bandTest_inf hL, inf_idem,
    ← split_step _ _ rfl, relabel_symm_cancel qid]

theorem day_sup_length : (W.day true L ⊔ W.day false L).length = (boundary).length + 2 := by
  have h := valuation (W.day true L) (W.day false L)
  rw [W.day_inf hL, W.day_length _ hL, W.day_length _ hL] at h
  linarith

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
