module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Bounded joins of scores, via open levels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Score

open Set

variable {L : Type*} [CompleteLattice L]
  {ι : Type*} {f : ι → Score L}

/-- A join formula on open levels suffices to test the least upper bound. -/
lemma joined_of_gt {g : Score L} (h : ∀ t, g.gt t = ⨆ i, (f i).gt t) :
    IsLUB (range f) g := by
  constructor
  · rintro _ ⟨i,rfl⟩
    rw [le_iff_gt]
    intro t
    rw [h]
    exact le_iSup (fun j => (f j).gt t) i
  · intro x hx
    rw [le_iff_gt]
    intro t
    rw [h]
    apply iSup_le
    intro i
    exact le_iff_gt.mp (hx (mem_range_self i)) t

variable [Nonempty ι]

private lemma joined_aux (h : BddAbove (range f)) : ∃ g : Score L,
    ∀ t, g.gt t = ⨆ i, (f i).gt t := by
  let p (t : ℝ) := ⨆ i, (f i).gt t
  have hp : Antitone p := fun _ _ ht => iSup_mono fun _ => gt_antitone _ ht
  have hs : ⨆ t, p t = ⊤ := by
    unfold p
    rw [iSup_comm]
    simp
  have hi : ⨅ t, p t = ⊥ := by
    obtain ⟨g,hg⟩ := h
    refine bot_unique (le_trans ?_ (g.iInf_gt_eq_bot.le))
    exact iInf_mono fun t => iSup_le fun i => le_iff_gt.mp (hg (mem_range_self i)) t
  refine ⟨ofAntitone p hp hs hi, fun t => ?_⟩
  rw [gt_ofAntitone]
  apply le_antisymm (iSup₂_le fun s ht => hp ht.le)
  refine iSup_le fun i => ?_
  rw [(f i).gt_eq t]
  exact iSup_mono fun s => iSup_mono fun _ => le_iSup (fun j => (f j).gt s) i

lemma exists_joined (f : ι → Score L) (h : BddAbove (range f)) :
    ∃ g, IsLUB (range f) g := by
  obtain ⟨g,hg⟩ := joined_aux h
  exact ⟨g,joined_of_gt hg⟩

lemma gt_of_joined {g : Score L} (h : IsLUB (range f) g) (t : ℝ) :
    g.gt t = ⨆ i, (f i).gt t := by
  obtain ⟨x,hx⟩ := joined_aux (f := f) ⟨g,h.1⟩
  rw [h.unique (joined_of_gt hx)]
  exact hx t

end OAI.NumberTheory.Langlands.Score
