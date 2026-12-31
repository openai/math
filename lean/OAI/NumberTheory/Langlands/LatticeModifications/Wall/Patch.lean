module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Coil
public import OAI.NumberTheory.Langlands.AG.EStamp.Partition
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-!
# Patches

Splitting a Drape stamp on twisted special fibres by clopen stable selectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l : ℕ}
  {r r' : Reed S} {h : l ≤ r.level} {h' : l ≤ r'.level}

namespace Lug.Hom

variable {Z W : Lug S l} (k : Hom Z W)

lemma twist_closed (hc : ClosedImm k.f) : ClosedImm (k.twist r h) :=
  hc.base (k.twist_pullback _ _).flip

lemma image_stable {v} (hv : (Z.twist r h).gd.Stable v) :
    (W.twist r h).gd.Stable (ptMap (k.twist r h) '' v) :=
  ((k.twist_equivariant _ _).cart_of_level rfl).image hv

lemma swivel_square (t : r'.Map r) :
    IsPullback (k.twist r' h') (Z.swivel t h' h) (W.swivel t h' h) (k.twist r h) := by
  apply IsPullback.of_right _ (k.swivel t h' h) (W.swivel_pullback t h' h).flip
  rw [k.twist_map,k.twist_map]
  exact (Z.swivel_pullback t h' h).flip

end Lug.Hom

namespace Drape

open Langlands

variable {T : Trait S} {M : Model (.plain S l) T} (D : Drape M)

abbrev zone (v : Set (D.Q.twist r h).space.Pt) : Set (M.lug.twist r h).space.Pt :=
  ptMap (D.qHom.twist r h) '' v

lemma zone_closed {v : Set (D.Q.twist r h).space.Pt} (c : IsClosed v) : IsClosed (D.zone v) :=
  (D.qHom.twist_closed D.q_closed).pt.isClosedMap v c

lemma zone_sub (v : Set (D.Q.twist r h).space.Pt) : D.zone v ⊆ (D.spiral r h).supp := by
  rw [← D.twist_range]
  exact Set.image_subset_range ..

lemma zone_compl (v : Set (D.Q.twist r h).space.Pt) :
    D.zone vᶜ = (D.spiral r h).supp \ D.zone v := by
  rw [← D.twist_range]
  exact Set.image_compl_eq_range_sdiff_image
    (D.qHom.twist_closed D.q_closed).pt.injective _

lemma zone_pull (t : r'.Map r) (v : Set (D.Q.twist r h).space.Pt) :
    D.zone (ptMap (D.Q.swivel t h' h) ⁻¹' v) =
      ptMap (M.lug.swivel t h' h) ⁻¹' D.zone v :=
  (D.qHom.swivel_square t).pt_image_preimage _

structure Patch (r : Reed S) (h : l ≤ r.level) (v : Set (D.Q.twist r h).space.Pt) where
  s : EStamp (M.lug.twist r h).gd
  part : (D.spiral r h).Part s
  supp : s.supp = D.zone v

lemma patch_exists {v : Set (D.Q.twist r h).space.Pt}
    (c : IsClopen v) (sv : (D.Q.twist r h).gd.Stable v) :
    Nonempty (D.Patch r h v) := by
  obtain ⟨s,hp,hs⟩ := (D.spiral r h).exists_part (D.zone_sub v)
    (D.zone_closed c.isClosed) (by rw [← D.zone_compl]; exact D.zone_closed c.compl.isClosed)
    (D.qHom.image_stable sv)
  exact ⟨⟨s,hp,hs⟩⟩

namespace Patch

variable {D} {v : Set (D.Q.twist r h).space.Pt} (p : D.Patch r h v)

lemma same (q : D.Patch r h v) : p.s.Same q.s :=
  p.part.unique q.part (p.supp.trans q.supp.symm)

def pull (t : r'.Map r) (h' : l ≤ r'.level) :
    D.Patch r' h' (ptMap (D.Q.swivel t h' h) ⁻¹' v) where
  s := p.s.pull (M.lug.swivel_equivariant t h' h).map
  part := by rw [← D.spiral_pull t h]; exact p.part.pull _
  supp := by rw [EStamp.pull_supp,p.supp,D.zone_pull]

end Patch
end Drape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
