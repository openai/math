module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Vessel

/-!
# Sewing the cube of completions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {T : Tray} {F : Face} {R : ℝ} {v : Vessel T F R} {Z : Badges}
variable {n : ℕ} {j : Fin n → Badges}

namespace Vessel
structure Halo (v : Vessel T F R) (Z : Badges) {n : ℕ} (j : Fin n → Badges) : Prop
    extends v.Base Z where
  low : ∀ i, Below T v.x (j i)
  face_j : ∀ i, (j i).face = v.L
  view_j : ∀ i, v.View (j i)
  dis : ∀ i, Disjoint Z (j i)
  pairs : Pairwise (Function.onFun Disjoint j)
  level : ∀ i, Vacuum.width (Z ∪ j i) = ray v.L (tower Z)
  bound : (tower Z : ℝ) ≤ v.height

namespace Halo
variable (g : v.Halo Z j)
include g

lemma unary (i) : (T.shelf F).Unary v.s (j i) :=
  ⟨(g.low i).valid,v.active,by rw [←slots_face,g.face_j]; exact v.fee.slots⟩

lemma square : (T.shelf F).Square v.s Z j := by
  refine ⟨g.hit.toUnary,g.unary,fun i => g.hit.lags (g.low i),g.dis,g.pairs,
    fun i => by rw [g.face_j]; exact g.face,?_⟩
  intro i k
  have e := (g.level i).trans (g.level k).symm
  rw [width_union (g.dis i),width_union (g.dis k),add_right_inj] at e
  exact funext fun x => Rat.cast_injective (α:=ℝ) (congr_fun e x)

lemma top (i) : UpTo v.height (Z ∪ j i) := by
  intro x; rw [g.level]
  exact ray_le g.bound v.height_pos.le x

lemma single (i) : v.Panel (Z ∪ j i) :=
  ⟨g.toView.union (g.view_j i),g.hit.add (g.low i),
    (g.top i).mono (by rw [v.wall_eq]; linarith [v.room_pos,v.height_pos])⟩

lemma double {i k} (d : i ≠ k) : v.Panel (Z ∪ j i ∪ j k) :=
  ⟨(g.single i).toView.union (g.view_j k),(g.single i).hit.add (g.low k),
    ((g.top i).union ((g.top k).sub subset_union_right)
      (disjoint_union_left.mpr ⟨g.dis k,g.pairs d⟩)).mono
        (by rw [v.wall_eq]; linarith [v.room_pos])⟩

lemma disjoint (i) : Disjoint (Z ∪ v.d.A) (j i) :=
  disjoint_union_left.mpr ⟨g.dis i,(g.view_j i).disj.symm⟩

lemma lags (i) : (T.shelf F).Lags (j i) (Z ∪ v.d.A) :=
  g.toBase.panel.raised.lags (g.low i)

end Halo
end Vessel

namespace Rise
variable {X A B : Tokens} {p : Ticket} {s : ℕ} {t : Token}
variable (k : Rise T F s p t R X A B) (c : Calendar T F) (r : 0 < R)

lemma halo (h : ∀ q ∈ T, n ≤ q.draft.n) :
    ∃ j : Fin n → Badges, (k.vessel c r).Halo (T.base (X ∪ A)) j := by
  obtain ⟨q,m,L,z,g⟩ := k.patch_lane c
  refine ⟨fun i => patch (page p s) q (T.base (X ∪ A)) i,
    k.base c r, ?_,fun _ => patch_face, ?_, fun _ => patch_disjoint,
    fun _ _ d => patch_pairs (fun e => d (Fin.ext e)), ?_, k.tower_le c⟩

  · intro i
    refine ⟨patch_sub m L z (i.isLt.trans_le (h _ m)),?_,
      fun _ => patch_lag c.names m g⟩
    intro _ a
    obtain ⟨_,w,rfl⟩ := mem_image.mp a
    exact (page_col w).2.trans k.balloon.hit.slot.symm
  · intro _
    exact ⟨subset_of_eq patch_face,patch_disjoint.symm,fun _ => patch_grain⟩
  · intro _
    rw [width_union patch_disjoint]
    exact patch_width (k.face c)

end Rise

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
