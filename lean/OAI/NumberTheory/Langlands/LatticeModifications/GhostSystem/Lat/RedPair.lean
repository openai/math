module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Bundle
public import OAI.NumberTheory.Langlands.AG.BK
import OAI.NumberTheory.Langlands.LatticeModifications.Modify
import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.ShrinkQuot
import OAI.NumberTheory.Langlands.AG.QC.PShortSeq.ShortSeq

/-! # Residues of two-step flags -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] {X : Space k}
    {G : GD X} {s : GhostSystem p G n} {r t f : ℕ} {L M N : s.Lat}

lemma Down.reverse (h : Down r L M) (hr : r ≤ n) : Down (n-r) M (L.shrink 1) :=
  fun _ _ x => (Lat.down_reverse hr).mpr (h x)

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

lemma pshort (h : Down r L M) (i : Down t M N) (j : Down f L N) :
    QC.PShortSeq (cmp i.le j.le h.le le_rfl).hom (cmp j.le h.le le_rfl i.le).hom := by
  refine .of_perfect p h.hasRank.isBundle ?_
  intro A _ x
  constructor
  · refine (injective_iff_map_eq_zero ((cmp ..).hom.appL x)).mpr (fun z => ?_)
    obtain ⟨v,rfl⟩ := M.surj_proj _ _ x z
    rw [QC.Hom.appL_apply, cmp_proj,j.proj_eq_zero,i.proj_eq_zero]; exact id
  · intro y
    constructor
    · obtain ⟨v,rfl⟩ := L.surj_proj _ _ x y
      rw [cmp_proj,h.proj_eq_zero]
      exact fun hv => ⟨M.proj _ _ x ⟨v.val,hv⟩,cmp_proj ..⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨v,rfl⟩ := M.surj_proj _ _ x z
      rw [cmp_proj,cmp_proj,h.proj_eq_zero]; exact v.property
  · intro z
    obtain ⟨v,rfl⟩ := L.surj_proj _ _ x z
    exact ⟨L.proj _ _ x v,cmp_proj ..⟩

namespace Down

abbrev bund (h : Down r L M) : Bund X :=
  ⟨_,h.hasRank.isBundle⟩

def cost (h : Down r L M) : BK X :=
  BK.cl h.bund

lemma cost_add (h : Down r L M) (i : Down t M N) (j : Down f L N) :
    h.cost + i.cost = j.cost :=
  (add_comm ..).trans (BK.seq (pshort h i j)).symm

lemma cost_shrink (d : ℕ) (h : Down r L M)
    (h' : Down t (L.shrink d) (M.shrink d)) :
    h.cost = h'.cost := by
  have := shrink_iso d h h'
  exact BK.iso (asIso (numberMap _ _ (L.shrink_number d) (M.shrink_number d)).hom)

end Down

def redBK (L : s.Lat) := L.down_shrink.cost

lemma Down.redBK (h : Down r L M) (hr : r ≤ n) : L.redBK = M.redBK := by
  have i := h.reverse hr
  have j := i.reverse (Nat.sub_le ..)
  unfold Lat.redBK
  rw [← h.cost_add i, ← i.cost_add j, add_comm, h.cost_shrink 1 j]

lemma redBK_shrink (L : s.Lat) (d : ℕ) : (L.shrink d).redBK = L.redBK := by
  induction d with
  | zero => simp
  | succ d hd =>
    rw [Nat.cast_succ,add_comm,shrink_add, ← (L.shrink _).down_shrink.redBK le_rfl,hd]

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
