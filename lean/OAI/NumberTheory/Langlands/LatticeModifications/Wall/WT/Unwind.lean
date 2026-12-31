module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Swatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Face

/-!
# Undo a translation through two plaque levels
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


namespace WT
open Plaques Set MulOpposite Setting

variable {R : Roster} {D : Setting R} {U V : Subgroup R.JAll}
    {O O' : Set R.JAll} {c : Set D.D}

def newPatrol (j : R.JAll) (O : Set R.JAll) := (MulAut.conj j) '' O

lemma undo_action (j i : R.JAll) (d : D.D) :
    op j⁻¹ • op i • d = op ((MulAut.conj j) i) • op j⁻¹ • d := by
  rw [← mul_smul,← op_mul,← mul_smul,← op_mul]
  simp [MulAut.conj_apply,mul_assoc]

lemma undo_coin (j : R.JAll) (s : newPatrol j O ⊆ O')
    (h : D.plaques.Coin V O' c) :
    D.plaques.Coin (oldLevel j V) O (undo D j c) where
  small := D.plaques.trans_small h.small _
  fixed i hi := by
    ext d
    simp only [undo,mem_preimage,undo_action]
    exact h.fixed.memFD hi _
  indep i hi := by
    have hj : (MulAut.conj j) i ∈ O' \ (V : Set R.JAll) := ⟨s ⟨_,hi.1,rfl⟩,hi.2⟩
    refine disjoint_left.mpr fun d hd hn =>
      disjoint_left.mp (h.indep _ hj) hd ?_
    rw [mem_preimage, ← undo_action]
    exact hn

lemma undo_one (c : Set D.D) : undo D 1 c = c := by simp [undo]

lemma reads_undo (δ : ℤ) (j : R.JAll) (s : ℤ) (le : oldLevel j V ≤ U)
    (c : Set D.D) :
    (Dye.one (δ+s) (flood V c)).Reads j s some
      (Dye.one δ (flood U (undo D j c))) U := by
  refine Dye.reads_some rfl fun _ => ?_
  change flood U (undo D j c) = flood U (undo D j (flood V c))
  apply Subset.antisymm
  · rintro d ⟨i,hi,hd⟩
    exact ⟨i,hi, subset_flood _ _ hd⟩
  · apply (fixed_flood U _).flood_sub
    intro d hd
    obtain ⟨k,hk,hd⟩ := hd
    obtain ⟨i,rfl⟩ := (MulAut.conj j).surjective k
    refine ⟨i,le hk,?_⟩
    change op j⁻¹ • op i • d ∈ c
    rwa [undo_action]

lemma reads_flood (δ s : ℤ) (le : V ≤ U) (c : Set D.D) :
    (Dye.one (δ+s) (flood V c)).Reads 1 s some
      (Dye.one δ (flood U c)) U := by
  have h : oldLevel 1 V ≤ U := fun i hi => le (by simpa [oldLevel] using hi)
  simpa only [undo_one] using reads_undo δ 1 s h c

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
