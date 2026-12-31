module
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.Wires.RunningPeriod
import OAI.NumberTheory.Langlands.Wires.Running.RunMap

public section
namespace OAI.NumberTheory.Langlands.Wires
open Depths
open scoped Ac

variable {N C : Ac} [Abel C] [Measured C] [Depths C]
  {W : Wires N C} {X Y Z : N} {f : W.Mat X Y} {t : ℝ}

section
variable [Tensor N] {S : Store} (R : W.Running S)

lemma Running.crk_move (m : S.Move) (d : ℝ) (g : W.Mat X Y) :
    W.crk d (R.stored.move m g) = W.crk d g := by
  unfold crk
  rw [R.coeff_move, R.rk_move]

lemma Reaches.move (h : W.Reaches f t) (m : S.Move) :
    W.Reaches (R.stored.move m f) t := by
  obtain ⟨d, hd⟩ := exists_gt (max t 0)
  rw [reaches_iff_crk hd, R.crk_move, R.crk_move, ← reaches_iff_crk hd]
  exact h

lemma Delay.move (h : W.Delay f t) (m : S.Move) :
    W.Delay (R.stored.move m f) t := by
  unfold Delay at *
  rw [R.coeff_move, h, Stored.move_zero]

lemma Period.move (h : W.Period f t) (m : S.Move) :
    W.Period (R.stored.move m f) t :=
  ⟨h.rank, h.delay.move R m, h.reaches.move R m⟩
end


lemma period_of_iso (h : f.IsIso) : W.Period f 0 where
  rank := by
    rw [← W.len_eval_one, ← W.len_eval_one]
    exact (len C).iso ((W.win 1).iso h.iso)
  delay := (delay_iff le_rfl).mpr (by rw [D_nonpos le_rfl]; exact le_top)
  reaches d := by
    have h' : (W.coeff f d).IsIso := (W.win d).map_isIso h
    rw [h'.epic.range]
    exact le_top


lemma Period.seq_iso (h : W.Period f t) {g : W.Mat Y Z} (hg : g.IsIso) :
    W.Period (f ≫ₐ g) t where
  rank := h.rank.trans (period_of_iso hg).rank
  delay := by
    rw [Delay, W.coeff_seq, show W.coeff f t = 0 from h.delay, Mor.zero_seq]
  reaches d := by
    have h' : (W.coeff g d).IsIso := (W.win d).map_isIso hg
    rw [W.coeff_seq, Mor.range_seq, h.range]
    exact le_push_D _ h'.epic

lemma Period.iso_seq (h : W.Period f t) {g : W.Mat Z X} (hg : g.IsIso) :
    W.Period (g ≫ₐ f) t where
  rank := (period_of_iso hg).rank.trans h.rank
  delay := by
    rw [Delay, W.coeff_seq, show W.coeff f t = 0 from h.delay, Mor.seq_zero]
  reaches d := by
    have h' : (W.coeff g d).IsIso := (W.win d).map_isIso hg
    rw [W.coeff_seq, Mor.range_seq, h'.epic.range, Mor.push_top, h.range]

end OAI.NumberTheory.Langlands.Wires
