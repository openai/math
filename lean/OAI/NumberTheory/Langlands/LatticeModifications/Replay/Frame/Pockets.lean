module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Frame
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.SbFactor

/-! # Frame pockets -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording
open scoped Ac

variable {E : Ac.{0}} [Abel E] {T : E} {J : Type} [Fintype J]

omit [Fintype J] in
lemma Frame.label_pos [LinearOrder J] (j : J) : (⊥ : Label J) < Frame.label j :=
  WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)

namespace Frame.Valid

variable {F : Frame T J} (v : F.Valid)
include v

lemma off_e (s) {j} (h : j ∉ s) : F.off s ≫ₐ F.e j = F.e j := by
  unfold Frame.off
  rw [Mor.sum_seq, Finset.sum_eq_single_of_mem j (by simpa), v.idem]
  exact fun _ _ => v.diff

lemma off_zero (x : El F.X) (s) :
    F.off s x = 0 ↔ ∀ j ∉ s, F.e j x = 0 := by
  constructor
  · intro e j h
    rw [← v.off_e s h]
    simp [e]
  · intro h
    rw [Frame.off, Mor.sum_apply]
    exact Finset.sum_eq_zero fun j hj => h j (by simpa using hj)

lemma pocket_mem (z : El F.Z) (s) :
    F.z z ∈ F.pocket s ↔ ∀ j ∉ s, F.e j (F.h z) = 0 := by
  rw [←v.off_zero]
  constructor
  · rintro ⟨y,h,e⟩
    obtain rfl := v.monic e
    simpa using h
  · intro h
    exact ⟨z,by simpa,rfl⟩

set_option linter.unusedSectionVars false in
lemma pocket_le (s) : F.pocket s ≤ F.z.range := by
  rintro _ ⟨z,_,rfl⟩; exact ⟨_,rfl⟩

lemma pocket_mono : Monotone F.pocket := by
  intro s t h x hx
  obtain ⟨z,rfl⟩ := v.pocket_le _ hx
  exact (v.pocket_mem ..).mpr fun j a => (v.pocket_mem ..).mp hx j (mt (@h _) a)


lemma pocket_empty : F.pocket ∅ = F.z.push F.h.ker := by
  simp [Frame.pocket, Frame.off, v.total]

lemma pocket_univ : F.pocket Set.univ = F.z.range := by
  refine le_antisymm (v.pocket_le _) ?_
  rintro _ ⟨z,rfl⟩
  simp [v.pocket_mem]

variable [LinearOrder J]

omit [LinearOrder J] in
lemma flag_mono : Monotone F.flag := by
  intro s t h
  unfold Frame.flag
  split
  · rename_i hx; rw [ite_eq_left (h hx)]
  split
  · rename_i hx
    split
    · exact le_top
    · rw [ite_eq_left (h hx)]
      exact v.pocket_mono (Set.preimage_mono h)
  · exact bot_le

lemma flag_post : F.flag (Set.Iio ⊤) = F.z.range := by
  rw [Frame.flag, ite_eq_right (by simp), ite_eq_left (by simp)]
  convert v.pocket_univ using 2
  ext j; simp [Frame.label]

lemma flag_first : F.flag (Set.Iic ⊥) = F.z.push F.h.ker := by
  rw [Frame.flag, ite_eq_right (by simp), ite_eq_left (by simp)]
  convert v.pocket_empty using 2
  ext j; rw [Set.mem_preimage, Set.mem_Iic]; exact iff_of_false (not_le.mpr (label_pos j)) (by simp)

end Frame.Valid

namespace Frame

variable [LinearOrder J] (F : Frame T J)

lemma flag_le (j) : F.flag (Set.Iic (label j)) = F.pocket (Set.Iic j) := by
  rw [flag, ite_eq_right (by simp [label]), ite_eq_left (by simp)]
  congr 1; ext; simp [label]

lemma flag_lt (j) : F.flag (Set.Iio (label j)) = F.pocket (Set.Iio j) := by
  rw [flag, ite_eq_right (by simp), ite_eq_left (by exact label_pos _)]
  congr 1; ext; simp [label]

end Frame

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
