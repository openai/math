module

public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.AFBasic

/-! # Pullback square with prescribed projection range -/

public noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Abel C] {X Y Z : C}

theorem Mor.exists_weakPull (f : Mor X Z) (g : Mor Y Z) :
    ∃ (D : C) (i : Mor D X) (j : Mor D Y),
      i ≫ₐ f = j ≫ₐ g ∧ i.range = f.pull g.range := by
  let h := bip.desc f (-g)
  let k := h.ker.incl
  have e : (k ≫ₐ bip.fst) ≫ₐ f = (k ≫ₐ bip.snd) ≫ₐ g := by
    apply Mor.ext
    intro x
    have : k x ∈ h.ker := h.ker.incl_mem x
    simpa [h, ← sub_eq_add_neg, sub_eq_zero] using this
  refine ⟨_, _, _, e, le_antisymm ?_ ?_⟩
  · rw [← Mor.push_le_iff, ← Mor.range_seq, e]
    exact Mor.range_seq_le ..
  · rintro x ⟨y,r⟩
    have hp : bip.pair x y ∈ h.ker := by simp [h,r]
    obtain ⟨p,hp⟩ : bip.pair x y ∈ k.range := by simpa [k] using hp
    exact ⟨p, by simp [hp]⟩

theorem AF.Exact.exists_lift_epi {D : Ac} [Abel D] {F : AF C D} (h : F.Exact)
    (f : Mor X Z) {g : Mor Y Z} (hg : (F.map g).Epic) :
    ∃ (W : C) (i : Mor W X) (j : Mor W Y), (F.map i).Epic ∧ i ≫ₐ f = j ≫ₐ g := by
  obtain ⟨_,i,j,e,r⟩ := f.exists_weakPull g
  refine ⟨_,i,j,?_,e⟩
  rw [Mor.epic_iff_range, ← h.sub_range, r, h.sub_pull, h.sub_range, hg.range, Mor.pull_top]

end OAI.NumberTheory.Langlands
