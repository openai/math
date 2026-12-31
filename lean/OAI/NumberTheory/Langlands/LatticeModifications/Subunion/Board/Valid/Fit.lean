module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board.Valid.Shell
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Residue

/-!
# Local refinement of the overlap condition
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Collapse

namespace Board
variable {α : Type} {a : Regalia α}
  {P : Desk} {J : Type} {b : Board a P J}

namespace Valid
variable (v : b.Valid) {s t : Set J}
include v

lemma fits_empty : (b.post ∅).Fits := by
  have d := (v.split (disjoint_bot_left (a := (∅ : Set J)))).apart
  exact (Desk.ZeroOn.apart d _).larger (by simp [post])

lemma fits_left (d : Disjoint s t) (h : (b.post (s ∪ t)).Fits) :
    (b.post s).Fits := by
  change P.ZeroOn [b.g s,b.f s] _
  change P.ZeroOn [b.g (s ∪ t),b.f (s ∪ t)] _ at h
  refine .cover ⟨_,by simp,(v.split d).rest⟩ ?_ ?_
  · refine ((v.shell_near d).symm.larger (by simp)).trans (h.mono ?_)
    intro e i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl
    · exact ⟨_,by simp,.refl _⟩
    · exact ⟨_,by simp,(v.split d).left⟩
  · exact (Desk.ZeroOn.apart (v.split d).apart _).larger (by simp)

lemma fits_mono (h : (b.post t).Fits) (i : s ⊆ t) : (b.post s).Fits :=
  v.fits_left (t := t \ s) Set.disjoint_sdiff_right
    (by rw [Set.union_sdiff_cancel i]; exact h)

private lemma fits_patch (d : Disjoint s t) (h : (b.post s).Fits) :
    P.ZeroOn [b.f s,b.g (s ∪ t),b.f (s ∪ t)]
      ((b.post (s ∪ t)).shell - (b.post (s ∪ t)).nrm) := by
  change P.ZeroOn [b.g s,b.f s] _ at h
  refine ((v.shell_near d).larger (by simp)).trans (h.mono ?_)
  intro e i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl
  · exact ⟨_,by simp,(v.split d).down⟩
  · exact ⟨_,by simp,.refl _⟩

lemma fits_union (d : Disjoint s t) (h : (b.post s).Fits) (k : (b.post t).Fits) :
    (b.post (s ∪ t)).Fits := by
  change P.ZeroOn [b.g (s ∪ t),b.f (s ∪ t)] _
  refine .cover ⟨_,by simp,(v.split d).join⟩ (v.fits_patch d h) ?_
  rw [Set.union_comm]
  exact v.fits_patch d.symm k

lemma fits_of_finite (fin : s.Finite) (i : ∀ j ∈ s, (b.post {j}).Fits) :
    (b.post s).Fits := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact v.fits_empty
  | @insert j s hj _ ih =>
    rw [Set.insert_eq]
    exact v.fits_union (Set.disjoint_singleton_left.mpr hj)
      (i _ (Set.mem_insert _ _)) (ih fun k hk => i k (.inr hk))

end Valid
end Board
end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
