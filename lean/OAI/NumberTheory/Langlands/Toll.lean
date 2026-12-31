module

public import OAI.NumberTheory.Langlands.Obs.Deficit
import Mathlib.Tactic.LinearCombination

/-!
Protection of range after specialization via comparison tolls.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} {S U : RankPP C} {X Y : C}

namespace RankPP

variable (S)

/-- Cost of requiring that the relation `R`, restricted to `b`, take values
congruent to the comparator `F` modulo `v`. We deduct the codimension of `b`.
May be negative for a partial relation. -/
def toll (R F : S.pred (bip X Y)) (b : S.pred X) (v : S.pred Y) : ℝ :=
  gap R (S.pre bip.fst b ⊓ S.fat F v) - gap ⊤ b

theorem toll_le (R R' F : S.pred (bip X Y)) (b v) :
    S.toll R F b v ≤ dist R R' + S.toll R' F b v := by
  unfold toll
  rw [← add_sub_assoc]
  exact sub_le_sub_right ((gap_triangle ..).trans (add_le_add (S.gap_le_dist ..) le_rfl)) _

end RankPP

namespace Obs.GoodFn

variable {o : Obs S U} {F : S.pred (bip X Y)}

/-- Joints witnessing the comparison can be specialized. Their projection to
the input covers a part of `sp b` whose codimension is bounded by the toll
plus the deficit. -/
theorem barrier (h : o.GoodFn F) (R : S.pred (bip X Y)) (b v) :
    gap (U.image (o.sp F) (o.sp b)) (U.ran (o.sp R) ⊔ o.sp v) ≤
      o.deficit R + o.scale * S.toll R F b v := by
  let A := R ⊓ (S.pre bip.fst b ⊓ S.fat F v)
  have ha : o.sp A ≤ o.sp R := o.mono inf_le_left
  have hd : U.dom (o.sp A) ≤ o.sp b :=
    o.inc _ (S.map_le_iff.mpr (inf_le_right.trans inf_le_left))
  have hf : o.sp A ≤ U.fat (o.sp F) (o.sp v) := by
    rw [← h.sp_fat]
    exact o.mono (inf_le_right.trans inf_le_right)
  have hi : U.image (o.sp F) (U.dom (o.sp A)) ≤ U.ran (o.sp R) ⊔ o.sp v := by
    simp only [pp_chase, h.sp_fn.mem]
    rintro _ ⟨x, ⟨y, hxy⟩, rfl⟩
    have hv := U.model.mono hf hxy
    rw [h.sp_fn.mem_fat] at hv
    exact ⟨y, _, ⟨x, U.model.mono ha hxy⟩, U.model.neg_mem hv, by simp⟩
  apply (gap_anti_right hi _).trans
  apply (U.gap_image ..).trans
  rw [gap, inf_eq_right.mpr hd, o.rk_sp, o.deficit_eq, o.rk_top, RankPP.toll, gap, gap,
      top_inf_eq]
  have e := (U.rk_mulVal_add_dom (o.sp A)).trans (o.rk_sp A)
  have e' := (U.rk_mulVal_add_dom (o.sp R)).trans (o.rk_sp R)
  linear_combination rk_mono (U.mulVal_mono ha) - e + e'

end Obs.GoodFn

namespace RankPP

variable (S)

theorem toll_fat (R F : S.pred (bip X Y)) (b) {u v} (hu : u ≤ v) :
    S.toll (S.fat R u) F b v = S.toll R F b v := by
  have h : S.map bip.inr u ≤ S.pre bip.fst b ⊓ S.fat F v :=
    le_inf (S.map_le_iff.mp (by rw [← S.map_seq]; simp))
      ((S.map_mono _ hu).trans le_sup_right)
  unfold toll
  rw [Langlands.gap_eq, RawPP.fat, sup_assoc, sup_eq_right.mpr h, ← Langlands.gap_eq]

end RankPP

namespace RawPP.IsFn

variable {F D : S.pred (bip X Y)} (h : S.IsFn F)

include h

theorem image_gc : GaloisConnection (S.image F) (S.image (S.rev F)) := by
  intro p q
  simp [pp_chase, h.mem]

theorem gap_image_eq (b v) :
    gap (S.image F b) v = gap b (S.image (S.rev F) v) :=
  le_antisymm
    ((gap_anti_right (h.image_gc.l_u_le v) _).trans (S.gap_image ..))
    ((gap_mono_left (h.image_gc.le_u_l b) _).trans (S.gap_image ..))

theorem toll_plus (k : S.IsFn D) (b v) :
    S.toll (S.plus D F) F b v = gap (S.image D b) v := by
  let R := S.plus D F
  let p := b ⊓ S.image (S.rev D) v
  have e : R ⊓ (S.pre bip.fst b ⊓ S.fat F v) = R ⊓ S.pre bip.fst p := by
    rw [S.eq_iff, S.model.forall_bip]
    simp [p, R, h.mem_fat, (k.plus h).mem, k.act_plus h, S.model.mem_image, k.mem]
  have g := S.gap_map_eq bip.fst R p
  change gap (S.dom (S.plus D F)) _ = _ at g
  rw [(k.plus h).1, gap, top_inf_eq] at g
  rw [RankPP.toll, gap, e, ← gap, ← g, gap, top_inf_eq, k.gap_image_eq, gap]
  simp [p]

theorem dist_fat_plus (k : S.IsFn D) (v) :
    dist (S.fat (S.plus D F) v) (S.fat F v) = 2 * gap (S.ran D) v := by
  have e := (S.toll_fat (S.plus D F) F ⊤ (le_refl v)).trans (h.toll_plus k ..)
  rw [RankPP.toll, S.pre_top, top_inf_eq, gap_self, sub_zero, S.image_top] at e
  rw [← e, dist_eq_rdist, rdist, two_mul]
  congr 1
  rw [gap, gap, h.rk_fat, (k.plus h).rk_fat, inf_comm]

end RawPP.IsFn

end OAI.NumberTheory.Langlands
