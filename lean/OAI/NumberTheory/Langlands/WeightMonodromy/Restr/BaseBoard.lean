module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Helpers

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.WinBasic
import OAI.NumberTheory.Langlands.BandGrid

/-!
# Board to box

Base window has degree one. Reading to the box is therefore an
isomorphism. Low vertices are functorial under both horizontal
shrink and label coarsening.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Incidence Sparse
open scoped Ac

variable {K F : GField} (r : Request K F)

namespace Request

variable (v : r.V)

theorem top_eq : r.top v = 0 := neg_add_cancel _

theorem baseFloor_v : r.baseFloor v v = r.base v := ite_eq_left rfl

theorem baseFloor_nonpos : r.baseFloor v ≤ 0 := by
  intro w
  rw [baseFloor]
  split
  · exact neg_nonpos.mpr (r.height_pos v).le
  · exact le_rfl

theorem degree_baseFloor : r.world.degree (r.baseFloor v) = 1 := by
  rw [World.degree, World.dot, Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · rw [baseFloor_v, ← mul_neg, ← zero_sub, ← r.top_eq v, r.mul_sub]
  · intro w _ h
    rw [baseFloor, ite_eq_right h, mul_zero]

end Request

namespace Diagram.Valid

variable {r} {C : Ac.{0}} [Abel C] [Measured C]
  {D : Diagram C r.V r.A K.G} (hd : D.Valid r.world)
  {x y : r.A → ℝ}
include hd

theorem range_baseRead (v : r.V) (hx : 0 ≤ width x) :
    (r.baseRead D v x).range = ⊤ := by
  have hz : IsZeroA (D.box x 0) := by
    apply len_faithful C
    rw [hd.len_box hx]
    simp [World.degree, World.dot]
  have hk := hd.floor_kernel hx (r.baseFloor_nonpos v)
  rw [hz.eq_to (D.shrink _ _ _ _), Mor.ker_zero] at hk
  apply top_unique
  rw [hk]
  refine Finset.sup_le (fun w _ => ?_)
  by_cases h : w = v
  · subst w
    rw [r.baseFloor_v, Pi.zero_apply, ← r.top_eq v]
    exact le_rfl
  · rw [show r.baseFloor v w = 0 from ite_eq_right h, Pi.zero_apply]
    have hs : IsZeroA ((D.loc w).slab x 0 0) := ((hd.basic w).slab hx).zero le_rfl
    rw [hs.eq_from (D.read w _ _ _ _), Mor.range_zero]
    exact bot_le

theorem baseRead_isIso (v : r.V) (hx : 0 ≤ width x) :
    (r.baseRead D v x).IsIso := by
  rw [(len_faithful C).isIso_iff, Length.rk, hd.range_baseRead v hx, Length.sb_top,
    hd.len_board v hx, hd.len_box hx, r.degree_baseFloor]
  simp

theorem baseRead_shrink (v : r.V) (hyx : y ≤ x) (hy : 0 ≤ width y) :
    ((D.loc v).shrink x y).seg (r.base v) (r.top v) ≫ₐ r.baseRead D v y =
      r.baseRead D v x ≫ₐ D.shrink x (r.baseFloor v) y (r.baseFloor v) :=
  (hd.read_shrink v hyx hy le_rfl (r.baseFloor_v v).ge _).symm

private theorem row_shrink' (hyx : y ≤ x) (hy : 0 ≤ width y)
    (a : r.V → ℝ) {w : ℝ} (hw : 0 ≤ w)
    {J J' : Band K.G} (h : J ≤ J')
    (hJ : r.world.Short J) (hJ' : r.world.Short J')
    (t : r.V → ℝ) :
    (D.shrink x a y a).push (row D r.world x a w J t) ≤
      row D r.world y a w J' t := by
  rw [Mor.push_le_iff, row]
  refine Finset.sup_le (fun v _ => Mor.push_le_iff.mp ?_)
  rw [row]
  apply Finset.le_sup_of_le (Finset.mem_univ v)
  have hr : r.world.hub v y ≤ r.world.hub v x := by
    unfold World.hub
    cases r.world.addr v
    · exact le_rfl
    · exact hyx _
  rw [ray, ray, test, test, ← Mor.range_seq, Mor.seq_assoc,
    hd.read_shrink v hyx hy le_rfl le_rfl, ← Mor.seq_assoc, ← Mor.seg_seq,
    (hd.basic v).emit_shrink hyx hy le_rfl hw hJ,
    ← (hd.basic v).send_emit hy hr le_rfl hw le_rfl h hJ',
    Mor.seg_seq, Mor.seq_assoc, Mor.range_seq]
  exact Mor.push_le_range ..

open GField

omit hd in
private theorem pool_short (r : Request K F) {L : GField}
    (h : L ≤ K) (a : L.G) :
    r.world.Short ((Band.one a 0 (1 / 16)).comap (res h)) := by
  have hp : (0 : ℝ) < 1 / 16 := by norm_num
  have hle : (Band.one a 0 (1 / 16)).comap (res h) ≤ Band.Ico 0 (1 / 16) := fun _ h => h.1
  apply le_trans (Band.span_mono hle)
  rw [Band.span, Band.left_Ico hp, Band.right_Ico hp]
  show (1 : ℝ) / 16 - 0 ≤ 1 / 10
  norm_num

/-- On shrinking the width, each low vertex maps into the
corresponding low vertex even if coarsening the layout field. -/
theorem pool_shrink (v : r.V) (hyx : y ≤ x) (hy : 0 ≤ width y)
    (M : ℝ) (K₀ : GField) {L L' : GField}
    (h : L ≤ K) (h' : L' ≤ L) (a : L.G) :
    (((D.loc v).shrink x y).seg (r.base v) (r.top v)).push
        (pool r D v x M K₀ h a) ≤
      pool r D v y M K₀ (h'.trans h) (res h' a) := by
  unfold pool
  rw [Mor.push_le_iff, ← Mor.seq_pull, hd.baseRead_shrink v hyx hy, Mor.seq_pull]
  apply Mor.pull_mono
  apply Mor.push_le_iff.mp
  refine hd.row_shrink' hyx hy _ (zero_le_one.trans (one_le_lowOrder _))
    ?_ (pool_short ..) (pool_short ..) _
  intro p hp
  rw [Band.mem_comap, Band.mem_one] at hp ⊢
  exact ⟨hp.1, (res_res ..).symm.trans (congrArg (res h') hp.2)⟩

end Diagram.Valid
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
