module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Bin
public import OAI.NumberTheory.ShaFiniteness.FS.Fine
public import OAI.NumberTheory.ShaFiniteness.Tape.Profile

/-!
# Whole interval as a bin

Preparation for compactness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS

open OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} [TapeTheory] (S : FS D)

def wholeBin : S.Bin where
  H := []
  lo := ⊥
  hi := ⊤
  a := 0
  δ := 0
  valid := S.valid_nil
  fine_lo := S.fine_bot
  fine_hi := S.fine_top
  le := bot_le
  a_nonneg := le_rfl
  δ_nonneg := le_rfl
  opt_lo := S.tape.opt_bot []
  opt_hi := by simpa using S.tape.opt_top []
  sp := History.on_nil _
  sp_lo := S.tape.sp_bot
  sp_hi := S.tape.sp_top

lemma respects_wholeBin {e : Gate →* Gate} (h : Function.Injective e) :
    S.wholeBin.Respects e where
  inj := h
  stable _ := History.on_nil _
  stable_lo _ := S.tape.stable_bot _
  stable_hi _ := S.tape.stable_top _

lemma wt_wholeBin (X) : S.wholeBin.wt X = len X := by
  simp only [Bin.wt, wholeBin, len_bot, sub_zero]

lemma mass_wholeBin : S.wholeBin.mass = 1 := by
  rw [Bin.mass, wt_wholeBin]; exact S.tape.total_cut

lemma score_wholeBin (B X) : S.wholeBin.score B X = S.tape.deg B X := by
  simp only [Bin.score, wholeBin, List.append_nil, S.tape.deg_bot, sub_zero, zero_mul, add_zero]

lemma value_wholeBin (B w) : S.wholeBin.value B w = len (S.tape.sol B w) := by
  change len (S.tape.sec (B ++ []) ⊤ (0+w)) - len (S.tape.sec (B ++ []) ⊥ (0+w)) = _
  rw [zero_add, List.append_nil, S.tape.sec_top, S.tape.sec_bot, Pi.bot_apply, len_bot, sub_zero]

lemma good_wholeBin {X} (h : S.Good X) : S.wholeBin.Good X := ⟨bot_le, le_top,h⟩

lemma fine_wholeBin {X} (h : S.Fine X) : S.wholeBin.Fine X := ⟨bot_le, le_top,h⟩

lemma deg_nil_lb {B w X} (h : S.tape.Opt B w X) : -|w| ≤ S.tape.deg [] X := by
  rw [S.tape.deg_nil]
  apply le_trans _ (S.tape.deg_le_neg_ht B X)
  have p : w * len X ≤ |w| :=
    (mul_le_mul (le_abs_self _) (S.tape.len_le_one X) (len_nonneg _) (abs_nonneg _)).trans_eq
      (mul_one _)
  linarith [h.eq, len_nonneg (S.tape.sol B w)]

end OAI.NumberTheory.ShaFiniteness.FS
