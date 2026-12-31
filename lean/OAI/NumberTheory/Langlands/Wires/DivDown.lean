module

public import OAI.NumberTheory.Langlands.Wires.Flow
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.Length.Sec

/-!
# Normalized distance decreases in shorter windows
-/

public section
namespace OAI.NumberTheory.Langlands.Wires
open scoped Ac
open Depths
universe u
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] (W : Wires N C)
  {X : N} {c d : ℝ} (S : Sb (W.eval d X)) {T : Sb (W.eval d X)}

lemma sb_div_down_le (hc : 0 < c) (h : c ≤ d) :
    (len C).sb ((W.down h _).push S) / c ≤ (len C).sb S / d := by
  rw [W.sb_down, Length.sb_D]
  have := W.balanced
  have a := (len C).sec_anti_left S.obj (le_refl 0) (sub_nonneg.mpr h) (sub_lt_self d hc)
  rw [Length.sec, Length.sec, sub_sub_cancel, sub_zero,
    (len C).h_killed ((W.killed_eval d _).sub S), Length.h_zero, sub_zero] at a
  exact a

lemma sb_div_down_eq (hc : 0 < c) (h : c ≤ d) (hf : (len C).Flat d S.obj) :
    (len C).sb ((W.down h _).push S) / c = (len C).sb S / d := by
  rw [W.sb_down, Length.sb_D]
  obtain ⟨r, hr⟩ := hf.linear
  have hd := hc.trans_le h
  unfold Length.sb
  rw [← (len C).h_killed hf.killed, hr, min_self, max_eq_left hd.le, hr,
    min_eq_left (sub_le_self _ hc.le), max_eq_left (sub_nonneg.mpr h)]
  rw [div_eq_div_iff hc.ne' hd.ne']
  ring

lemma gap_div_down_le (hc : 0 < c) (h : c ≤ d) (hf : (len C).Flat d T.obj) :
    gap ((W.down h _).push S) ((W.down h _).push T) / c ≤ gap S T / d := by
  rw [gap_eq, gap_eq, ← Mor.push_sup, sub_div, sub_div]
  exact sub_le_sub (W.sb_div_down_le _ hc h) (W.sb_div_down_eq _ hc h hf).symm.le

variable {S} in
lemma dist_div_down_le (hc : 0 < c) (h : c ≤ d)
    (hs : (len C).Flat d S.obj) (ht : (len C).Flat d T.obj) :
    dist ((W.down h _).push S) ((W.down h _).push T) / c ≤ dist S T / d := by
  change rdist _ _ / c ≤ rdist S T / d
  rw [rdist, rdist, add_div, add_div]
  exact add_le_add (W.gap_div_down_le _ hc h ht) (W.gap_div_down_le _ hc h hs)

end OAI.NumberTheory.Langlands.Wires
