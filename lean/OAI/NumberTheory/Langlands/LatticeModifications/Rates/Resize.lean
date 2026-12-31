module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Invoice
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.Sec
import Mathlib.Tactic.LinearCombination

/-!
# Transport margins through window widths

Through a larger window, the initial deficit bound propagates
with factor the width ratio (after price). Through a smaller
window nothing is lost. This is for one price, one site.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C]
variable {H h : ℝ} {A : FB C}
variable {l u m ε : ℝ}

lemma through_push_monic {X Y : C} {f : Mor X Y} (hf : f.Monic)
    (s : Sb X) (t : ℝ) :
    through (f.push s) t = through s t := by
  rw [through, through, ← push_spend, Mor.gap_gc,Mor.pull_push,hf.ker,sup_bot_eq]

lemma through_shift {X : C} (s : Sb X) {t d : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    through (spend d s) t = through s (t + d) - through s d := by
  have le : spend (t+d) s ≤ spend d s :=
    spend_anti (le_add_of_nonneg_left ht) _
  rw [through, through, through, ← spend_add ht hd, gap, gap, gap,
    inf_eq_right.mpr le, inf_eq_right.mpr (spend_le ..), inf_eq_right.mpr (spend_le ..)]
  ring

lemma through_down (le : h ≤ H) (s : Sb (win H A)) {t : ℝ} (ht : 0 ≤ t) :
    through ((down A le).push s) t = through s (t + (H-h)) - through s (H-h) := by
  rw [← through_shift _ (sub_nonneg.mpr le) ht,
    ← through_push_monic (monic_up A le) ((down A le).push s),
    ← Mor.seq_push,down_up]
  rfl

variable {s : Sb (win H A)}

omit [Measured C] in
lemma spend_top_win (A : FB C) (le : h ≤ H) :
    spend h ⊤ = (down A le).ker := by
  rw [spend, Mor.push_top]
  exact ExactA.iff_range.mp (tailProj_down A le).exact

lemma gap_down (le : h ≤ H) (s : Sb (win H A)) :
    gap s (spend h ⊤) = rk ((down A le).push s) := by
  rw [spend_top_win _ le, ← (down A le).pull_bot, ← Mor.gap_gc,
    gap_eq, sup_bot_eq,Sb.rk_bot,sub_zero]

lemma sealed_down_iff (le : h ≤ H) (hl : l ≤ h) :
    Sealed ((down A le).push s) l ε ↔ Sealed s l ε := by
  unfold Sealed
  rw [gap_down hl,gap_down (hl.trans le), ← Mor.seq_push,down_trans]

variable [LocalCore C]

lemma Exhibit.restrictWidth (he : Exhibit H s m u ε) (le : h ≤ H) :
    Exhibit h ((down A le).push s) m u ε := by
  refine exhibit_of_pos he.price ((thick_push_le ..).trans he.cap) he.err fun hu ↦ ?_
  rw [through_down _ _ (sub_nonneg.mpr hu.le), show h-u+(H-h) = H-u by ring]
  have c := through_cap he.cap (H-h)
  rw [max_eq_left (sub_nonneg.mpr le)] at c
  linarith only [he.test le_rfl,c]

lemma Invoice.restrictWidth (hi : Invoice H s m l u ε) (le : h ≤ H) :
    Invoice h ((down A le).push s) m l u ε :=
  ⟨hi.toExhibit.restrictWidth le, hi.contain.push _⟩

lemma Exhibit.enlarge {le : h ≤ H} (he : Exhibit h ((down A le).push s) m u ε)
    (hu : u < h) (cap : thick s ≤ m)
    {e : ℝ} (cost : ε * (H-u) ≤ e * (h-u)) :
    Exhibit H s m u e := by
  refine ⟨he.price, cap, ?_⟩
  have pos := sub_pos.mpr hu
  have small := he.test le_rfl
  rw [through_down _ _ pos.le, show h-u+(H-h)=H-u by ring] at small
  rw [max_eq_left (sub_nonneg.mpr (hu.le.trans le))]
  rw [← mul_le_mul_iff_left₀ pos]
  apply le_trans _ cost
  rw [through_h]
  rw [through_h,through_h] at small
  have z := sub_nonneg.mpr le
  have hz := sub_nonneg.mpr (hu.le.trans le)
  linear_combination (H-u)*small +
    (H-h) * ((len C).diff_le_profile_mul s.obj (sub_le_sub_left hu.le H)) +
    (h-u) * ((len C).profile_mul_le_h s.obj z)

lemma Invoice.enlarge {le : h ≤ H} (he : Invoice h ((down A le).push s) m l u ε)
    (hu : u < h) (hl : l ≤ h) (cap : thick s ≤ m)
    {e : ℝ} (cost : ε * (H-u) ≤ e * (h-u)) :
    Invoice H s m l u e := by
  have ee : ε ≤ e := by
    rw [← mul_le_mul_iff_left₀ (sub_pos.mpr hu)]
    exact le_trans (mul_le_mul_of_nonneg_left (by gcongr) he.toExhibit.err) cost
  exact ⟨he.toExhibit.enlarge hu cap cost,
    ((sealed_down_iff _ hl).mp he.contain).weaken le_rfl ee⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
