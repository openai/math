module

public import OAI.NumberTheory.Langlands.Defect
public import OAI.NumberTheory.Langlands.RelA.RelABasic
public import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Rank and defect of linear relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace RelA

open bip

variable (ℓ : Length C ℝ) (R : RelA X Y)

@[simp] theorem len_flip : ℓ.sb R.flip.sb = ℓ.sb R.sb := by
  rw [sb_flip, ℓ.sb_push_monic (swap X Y).hom_monic]

theorem inf_ker_fst : R.sb ⊓ fst.ker = (⊥ : Sb X).prod R.mulVal := by
  ext
  simp only [Sb.mem_inf, mem_sb, Mor.mem_ker, Sb.mem_prod, Sb.mem_bot, mem_mulVal]
  rw [and_comm]
  exact and_congr_right fun h => by rw [h]

theorem inf_ker_snd : R.sb ⊓ snd.ker = R.ker.prod (⊥ : Sb Y) := by
  ext
  simp only [Sb.mem_inf, mem_sb, Mor.mem_ker, Sb.mem_prod, Sb.mem_bot, mem_ker]
  exact and_congr_left fun h => by rw [h]

theorem len_eq_dom : ℓ.sb R.sb = ℓ.sb R.dom + ℓ.sb R.mulVal := by
  rw [dom_eq, ← ℓ.sb_push_add fst R.sb, inf_ker_fst, Length.sb_prod, Length.sb_bot, zero_add]

theorem len_eq_range : ℓ.sb R.sb = ℓ.sb R.range + ℓ.sb R.ker := by
  simpa using R.flip.len_eq_dom ℓ

theorem rank_eq_dom : R.rank ℓ = ℓ.sb R.dom - ℓ.sb R.ker := by
  unfold rank
  linarith [R.len_eq_dom ℓ, R.len_eq_range ℓ]

@[simp] theorem rank_flip : R.flip.rank ℓ = R.rank ℓ := (R.rank_eq_dom ℓ).symm

theorem len_push (A : Sb X) :
    ℓ.sb (R.push A) + ℓ.sb (R.ker ⊓ A) = ℓ.sb (R.dom ⊓ A) + ℓ.sb R.mulVal := by
  have ht : (R.ker.prod (⊥ : Sb Y)) ⊓ fst.pull A = (R.ker ⊓ A).prod ⊥ := by
    ext
    exact and_right_comm
  have h := (ℓ.sb_push_add snd (R.sb ⊓ fst.pull A)).trans
    (ℓ.sb_push_add fst _).symm
  rw [← push_eq, inf_right_comm _ _ snd.ker, inf_ker_snd, ht, Length.sb_prod,
    Length.sb_bot, add_zero, Mor.push_inf_pull, ← dom_eq, inf_assoc,
    inf_eq_right.mpr (fst.ker_le_pull A), inf_ker_fst, Length.sb_prod, Length.sb_bot,
    zero_add] at h
  exact h

theorem len_push_le (A : Sb X) : ℓ.sb (R.push A) ≤ ℓ.sb A + ℓ.sb R.mulVal := by
  refine (le_add_of_nonneg_right (ℓ.sb_nonneg (R.ker ⊓ A))).trans ?_
  rw [R.len_push]
  gcongr
  exact ℓ.sb_mono inf_le_right

theorem le_len_push (A : Sb X) : ℓ.sb A + R.rank ℓ - ℓ X + ℓ.sb R.mulVal ≤ ℓ.sb (R.push A) := by
  rw [R.rank_eq_dom]
  have hk : ℓ.sb (R.ker ⊓ A) ≤ ℓ.sb R.ker := ℓ.sb_mono inf_le_left
  linarith [R.len_push ℓ A, ℓ.modular R.dom A, ℓ.sb_le (R.dom ⊔ A)]

theorem rank_nonneg : 0 ≤ R.rank ℓ :=
  sub_nonneg.mpr (ℓ.sb_mono R.mulVal_le_range)

theorem rank_le_range : R.rank ℓ ≤ ℓ.sb R.range := sub_le_self _ (ℓ.sb_nonneg _)
theorem rank_le_dom : R.rank ℓ ≤ ℓ.sb R.dom := by simpa using R.flip.rank_le_range ℓ

theorem rank_le_src : R.rank ℓ ≤ ℓ X := (R.rank_le_dom ℓ).trans (ℓ.sb_le _)
theorem rank_le_tgt : R.rank ℓ ≤ ℓ Y := (R.rank_le_range ℓ).trans (ℓ.sb_le _)

theorem rank_eq_len : R.rank ℓ = ℓ.sb R.sb - ℓ.sb R.ker - ℓ.sb R.mulVal := by
  rw [len_eq_range, add_sub_cancel_right]; rfl

theorem rank_le_len : R.rank ℓ ≤ ℓ.sb R.sb := by
  rw [len_eq_range]
  exact (R.rank_le_range ℓ).trans (le_add_of_nonneg_right (ℓ.sb_nonneg _))

theorem rank_eq_both : R.rank ℓ = ℓ.sb R.dom + ℓ.sb R.range - ℓ.sb R.sb := by
  unfold rank
  rw [len_eq_dom, add_sub_add_left_eq_sub]

theorem rank_add_len_le : R.rank ℓ + ℓ.sb R.sb ≤ ℓ X + ℓ Y := by
  rw [rank_eq_both, sub_add_cancel]
  exact add_le_add (ℓ.sb_le _) (ℓ.sb_le _)

theorem le_rank_seq (S : RelA Y Z) :
    R.rank ℓ + S.rank ℓ - ℓ Y ≤ (R ≫ᵣ S).rank ℓ := by
  rw [rank]
  change _ ≤ ℓ.sb (R ≫ᵣ S).range - ℓ.sb (R ≫ᵣ S).mulVal
  rw [range_seq, mulVal_seq]
  linarith [S.le_len_push ℓ R.range, S.len_push_le ℓ R.mulVal]

theorem rank_seq_le_right (S : RelA Y Z) : (R ≫ᵣ S).rank ℓ ≤ S.rank ℓ := by
  unfold rank
  rw [range_seq, mulVal_seq]
  exact sub_le_sub (ℓ.sb_mono (S.push_le_range _)) (ℓ.sb_mono (S.mulVal_le_push _))

theorem rank_seq_le_left (S : RelA Y Z) : (R ≫ᵣ S).rank ℓ ≤ R.rank ℓ := by
  rw [← rank_flip ℓ R, ← rank_flip ℓ (_ ≫ᵣ _), flip_seq]
  exact S.flip.rank_seq_le_right ..

@[simp] theorem rank_seq_flip : (R ≫ᵣ R.flip).rank ℓ = R.rank ℓ :=
  le_antisymm (R.rank_seq_le_left ..) <| by
    simpa using (R ≫ᵣ R.flip).rank_seq_le_left ℓ R

theorem rank_of_le {R S : RelA X Y} (h : R ≤ S) :
    |R.rank ℓ - S.rank ℓ| ≤ ℓ.sb S.sb - ℓ.sb R.sb := by
  rw [abs_le]
  constructor
  · rw [rank_eq_len, rank_eq_len _ S]
    linarith [ℓ.sb_mono (ker_mono h), ℓ.sb_mono (mulVal_mono h)]
  · rw [rank_eq_both, rank_eq_both _ S]
    linarith [ℓ.sb_mono (dom_mono h), ℓ.sb_mono (range_mono h)]

@[simp] theorem rank_prod (S : RelA Z W) :
    (R.prod S).rank ℓ = R.rank ℓ + S.rank ℓ := by
  simp [rank, add_sub_add_comm]

@[simp] theorem rank_asRel (f : Mor X Y) : f.asRel.rank ℓ = ℓ.rk f := by
  simp [rank, Length.rk]

@[simp] theorem rank_refl : (refl X).rank ℓ = ℓ X := by simp [rank]

/-! ## Defect -/

theorem defect_eq : R.defect ℓ = ℓ X - R.rank ℓ + (ℓ Y - R.rank ℓ) := by
  rw [defect, two_mul, add_sub_add_comm]

@[simp] theorem defect_flip : R.flip.defect ℓ = R.defect ℓ := by simp [defect, add_comm]

theorem defect_nonneg : 0 ≤ R.defect ℓ := by
  rw [defect_eq]
  exact add_nonneg (sub_nonneg.mpr (R.rank_le_src _)) (sub_nonneg.mpr (R.rank_le_tgt _))

theorem src_le_defect : ℓ X - R.rank ℓ ≤ R.defect ℓ := by
  rw [defect_eq]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (R.rank_le_tgt _))

theorem tgt_le_defect : ℓ Y - R.rank ℓ ≤ R.defect ℓ := by simpa using R.flip.src_le_defect ℓ

theorem ker_le_defect : ℓ.sb R.ker ≤ R.defect ℓ := by
  refine le_trans ?_ (R.src_le_defect _)
  rw [rank_eq_dom]; linarith [ℓ.sb_le R.dom]

theorem mulVal_le_defect : ℓ.sb R.mulVal ≤ R.defect ℓ := by simpa using R.flip.ker_le_defect ℓ

theorem variation_le_defect : |ℓ X - ℓ Y| ≤ R.defect ℓ := by
  rw [defect_eq, abs_le]
  constructor <;> linarith [R.rank_le_src ℓ, R.rank_le_tgt ℓ]

theorem push_change (A : Sb X) : |ℓ.sb (R.push A) - ℓ.sb A| ≤ R.defect ℓ := by
  rw [abs_le]
  constructor
  · linarith [R.le_len_push ℓ A, R.src_le_defect ℓ, ℓ.sb_nonneg R.mulVal]
  · linarith [R.len_push_le ℓ A, R.mulVal_le_defect ℓ]

theorem defect_seq (S : RelA Y Z) :
    (R ≫ᵣ S).defect ℓ ≤ R.defect ℓ + S.defect ℓ := by
  unfold defect
  linarith [R.le_rank_seq ℓ S]

theorem le_defect_seq_add (S : RelA Y Z) :
    R.defect ℓ ≤ (R ≫ᵣ S).defect ℓ + S.defect ℓ := by
  unfold defect
  linarith [R.rank_seq_le_left ℓ S, S.rank_le_tgt ℓ]

theorem le_defect_seq_add' (S : RelA Y Z) :
    S.defect ℓ ≤ (R ≫ᵣ S).defect ℓ + R.defect ℓ := by
  unfold defect
  linarith [R.rank_seq_le_right ℓ S, R.rank_le_src ℓ]

@[simp] theorem defect_prod (S : RelA Z W) :
    (R.prod S).defect ℓ = R.defect ℓ + S.defect ℓ := by
  simp only [defect, rank_prod, Length.bip]
  linarith

theorem defect_asRel (f : Mor X Y) :
    f.asRel.defect ℓ = ℓ.sb f.ker + (ℓ Y - ℓ.rk f) := by
  rw [defect_eq, rank_asRel, ← ℓ.ker_add_rk f, add_sub_cancel_right]

theorem defect_monic {f : Mor X Y} (h : f.Monic) : f.asRel.defect ℓ = ℓ Y - ℓ X := by
  rw [defect_eq, rank_asRel, ℓ.rk_monic h, sub_self, zero_add]

theorem defect_epic {f : Mor X Y} (h : f.Epic) : f.asRel.defect ℓ = ℓ X - ℓ Y := by
  rw [defect_eq, rank_asRel, ℓ.rk_epic h, sub_self, add_zero]

theorem defect_isIso {f : Mor X Y} (h : f.IsIso) : f.asRel.defect ℓ = 0 := by
  rw [defect_monic ℓ h.monic, ℓ.isIso h, sub_self]

@[simp] theorem defect_refl : (refl X).defect ℓ = 0 := by simp [defect_eq]

end RelA

end OAI.NumberTheory.Langlands
