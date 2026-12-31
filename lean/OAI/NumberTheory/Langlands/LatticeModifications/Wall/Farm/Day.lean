module

public import OAI.NumberTheory.Langlands.WallPolicy

/-! # Reading supports and cutting vertical lines -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O} {dim : ℕ}

variable (h : M.Day dim)
include h

lemma mem_supp_iff {t : M.param.Touch} {x} (hx : t.center = ptMap M.spIncl x)
    {d} (hd : VDivR.Eff d) : x ∈ M.supp d ↔ 0 < t.eval d :=
  show ptMap M.spIncl x ∈ VDivR.supp d ↔ _ from hx ▸ t.center_mem h.good.toRegular hd

lemma exists_pt (t : M.param.Touch) :
    ∃ x, t.center = ptMap M.spIncl x := by
  obtain ⟨x,hx⟩ := h.sees (VDivR.eff_scalar M.param)
    ((t.center_mem h.good.toRegular (VDivR.eff_scalar _)).mpr (by simp))
  exact ⟨x,hx.symm⟩

lemma supp_scalar : M.supp (VDivR.scalar _) = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  obtain ⟨t,hx⟩ := h.center x
  rw [h.mem_supp_iff hx (VDivR.eff_scalar _)]
  simp

lemma supp_subset_iff {d e} (hd : VDivR.Eff d) (he : VDivR.Eff e) :
    M.supp d ⊆ M.supp e ↔
      ∀ t : M.param.Touch, 0 < t.eval d → 0 < t.eval e := by
  constructor
  · intro hde t
    obtain ⟨x,hx⟩ := h.exists_pt t
    rw [← h.mem_supp_iff hx hd, ← h.mem_supp_iff hx he]
    exact fun h => hde h
  · intro hde x
    obtain ⟨t,hx⟩ := h.center x
    rw [h.mem_supp_iff hx hd, h.mem_supp_iff hx he]
    exact hde t

lemma shade {d} (hd : VDivR.Eff d) : (M.cl d).Shade (M.supp d)ᶜ := by
  suffices (VDivR.cls d).Shade (VDivR.supp d)ᶜ from this.pull M.gdSp
  obtain ⟨n,hn,a,ha,e⟩ := hd
  rw [VDivR.supp_eq h.good.toRegular ha hn e]
  obtain ⟨L,rfl,s,hs⟩ := ha
  refine ⟨n,hn,L.line.cls,?_,L.line,rfl,s,hs.inv h.good,?_⟩
  · rw [← map_nsmul,e]
    exact VDivR.cls_of _
  · rw [hs.supp h.good.toRegular,s.zeroSet_eq,compl_compl]

lemma stable {d} (hd : VDivR.Eff d) : M.special.gd.Stable (M.supp d) :=
  compl_compl (M.supp d) ▸ (h.shade hd).stable.compl

lemma closed {d} (hd : VDivR.Eff d) : IsClosed (M.supp d) :=
  isOpen_compl_iff.mp (h.shade hd).isOpen

lemma weakAt {d} (hd : VDivR.Eff d) {x} (hx : x ∉ M.supp d) :
    M.cl d ∈ M.special.gd.weakAt x :=
  (h.shade hd).weakAt hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day
