module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glimpse
import OAI.NumberTheory.Langlands.AG.EStamp.Partition
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Bisecting a seam over the cap
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

open Langlands
open Langlands.AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {q : Eon} {r : ℕ}
open Set

variable [ReelBase R]
variable {c : S.Center} {T : Trait S} {n : ℕ+} (L : c.Latch T n)
variable (h : q.Valid S 0) (k : L.level ≤ q.l)

abbrev centerSeam := L.cloak.seam h c.i k Unit
abbrev qemb := L.cloak.qHom.twist (h.reed c.i Unit) k
abbrev semb := L.cloak.sHom.twist (h.reed c.i Unit) k

private lemma seam_range : range (ptMap (L.qemb h k)) = (L.centerSeam h k).supp := by
  rw [(L.cloak.qHom.twist_pullback _ k).range_ptMap,
    centerSeam, Drape.seam, EStamp.pull_supp]
  exact congrArg (_ ⁻¹'·) L.cloak.range

private lemma qemb_cap :
    ptMap (L.qemb h k) ⁻¹' (L.Ynode h k).cap = (L.Qnode h k).cap := by
  ext x
  change ptMap _ (ptMap _ x) ∈ (h.node _ _).cap ↔ ptMap _ x ∈ (h.node _ _).cap
  rw [← ptMap_comp]
  rfl

private lemma semb_cap :
    ptMap (L.semb h k) ⁻¹' (L.Ynode h k).cap = (L.Snode h k).cap := by
  ext x
  change ptMap _ (ptMap _ x) ∈ (h.node _ _).cap ↔ ptMap _ x ∈ (h.node _ _).cap
  rw [← ptMap_comp]
  rfl

private lemma core :
    ptMap (L.qemb h k) '' (L.Qnode h k).cap =
      (L.centerSeam h k).supp ∩ (L.Ynode h k).cap := by
  rw [← L.qemb_cap, ← L.seam_range, image_preimage_eq_inter_range, inter_comm]

lemma bisect (s : L.Sensor h k) : Nonempty (L.Cut h k) := by
  let e := L.centerSeam h k
  let Y := L.Ynode h k
  have closed : ClosedImm (L.qemb h k) :=
    L.cloak.q_closed.base (L.cloak.qHom.twist_pullback _ k).flip
  have c : IsClosed (e.supp \ (e.supp ∩ Y.cap)) := by
    rw [sdiff_self_inter, sdiff_eq, ← L.seam_range, inter_comm,
      ← image_preimage_eq_inter_range, preimage_compl, L.qemb_cap]
    exact closed.pt.isClosedMap _ s.cap.isOpen.isClosed_compl
  obtain ⟨b,p,j⟩ := e.exists_part inter_subset_left
    (e.closed_supp.inter Y.closed) c (e.stable_region.inter Y.stable)
  exact ⟨⟨b,p,j.trans (L.core h k).symm⟩⟩

abbrev sunnySeam : EStamp (L.Snode h k).gd :=
  (L.centerSeam h k).pull (L.cloak.sHom.twist_equivariant (h.reed c.i Unit) k).map

namespace Cut

variable {L h k} (B : L.Cut h k)

lemma quirky_subset : B.quirky.supp ⊆ (L.Qnode h k).cap := by
  rw [quirky, EStamp.pull_supp, B.supp, L.core, preimage_inter, L.qemb_cap]
  exact inter_subset_right

lemma sunny_part : (L.sunnySeam h k).Part B.sunny := B.part.pull _

lemma sunny_support :
    B.sunny.supp = (L.sunnySeam h k).supp ∩ (L.Snode h k).cap := by
  rw [sunny, EStamp.pull_supp, B.supp, L.core, preimage_inter, L.semb_cap,
      sunnySeam, EStamp.pull_supp]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Cut
