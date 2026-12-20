module
public import OAI.NumberTheory.ShaFiniteness.Bin.Board

/-!
# The remnant plate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin.Respects
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} {b : S.Bin} {e : Gate →* Gate}
  (h : b.Respects e) (s : S.menu)

private theorem shift_le (u d) (L : ((S.slot s).loc u).Lat) :
    (h.board s).shift u d (b.ind s u L) ≤ b.ind s u ((S.slot s).shift u d L) :=
  ((h.board s).shift_le _).mpr
    (h.sends_patch s (D.rat_lift (D.rat_pow ..)) u
      (by rw [D.rename_pow]; exact (S.slot s).sends_shift ..))

private theorem shift (u d) (L : ((S.slot s).loc u).Lat) :
    (h.board s).shift u d (b.ind s u L) = b.ind s u ((S.slot s).shift u d L) := by
  refine le_antisymm (h.shift_le ..) ?_
  have k := (h.board s).shift_mono u d (h.shift_le s u (-d) ((S.slot s).shift u d L))
  rwa [← Board.shift_add,← Board.shift_add,add_neg_cancel,neg_add_cancel,
    Board.shift_zero,Board.shift_zero] at k

set_option backward.isDefEq.respectTransparency false in
theorem stable_board {X} (k : (S.slot s).Stable (b.pre s X)) :
    (h.board s).Stable X := by
  intro q d
  have r := D.rat_lift (D.rat_pow q d)
  change (b.patch s s _).Stable X
  rw [patch,Hom.patch_eq (h.stable_vLo s r) (h.stable_vHi s r),
    Hom.Stable,Hom.interval_map_le,D.rename_pow]
  exact k _ _

theorem cal_board {X} (k : (S.slot s).Cal (b.pre s X)) :
    (h.board s).Cal X := by
  refine ⟨h.stable_board s k.stable, fun u => ?_⟩
  have k₀ : (S.slot s).Cal (b.vLo s) := S.tie.cal_view s b.fine_lo.good
  let L := (S.slot s).base u
  rw [← (h.board s).idx_shift_one u (h.stable_board s k.stable) (b.ind s u L),h.shift]
  change ((b.span s 0).red u X).idx _ _ = _
  unfold span
  erw [Bundle.red_interval]
  unfold ind
  erw [Tower.Sub.idx_intervalSub]
  change ((S.slot s).red u (b.pre s X)).idx _ _ -
    ((S.slot s).red u (b.vLo s)).idx _ _ = _
  rw [(S.slot s).idx_shift_one u k.stable, (S.slot s).idx_shift_one u k₀.stable,
    k.eq,k₀.eq,b.len_pre,mul_add]
  exact add_sub_cancel_right ..

theorem integral_vert {T : D.R} (k : T.Good D.n) {w w'} (hw : w + T.cost D.n ≤ w') :
    (b.span s w).Integral (b.span s w') ((h.board s).vert T) := by
  apply b.integral_patch s (h.stable_vLo_vert s k.rat) (h.stable_vHi_vert s k.rat)
  apply b.valid.current.integral_vert s (k.rename h.inj) (h.stable_rename k.rat)
  rw [Op.cost_rename h.inj, add_assoc]
  exact add_le_add_right hw _

@[implicit_reducible] def slot : Plate D S.W s.val where
  toBoard := h.board s
  calibrated := h.cal_board s (by rw [pre,Cut.pre_top]; exact S.tie.cal_view s b.fine_hi.good)
  fee_id := b.fee_span_id s
  fee_pow q w w' d hd hw := h.integral_vert s (D.good_pow q hd)
    (by rw [D.cost_pow q hd]; exact hw)
  pow_other u q hq d := h.sends_patch s (D.rat_lift (D.rat_pow ..)) u
    (by rw [D.rename_pow]; exact (b.valid.plate s).pow_other u hq d)
  le_enf u := Tower.Sub.intervalLat_mono _ _ _ ((b.valid.plate s).le_enf u)
  ram u := by
    change ((b.ind s u _).down _) ≤ _
    rw [ind,← Tower.Sub.intervalLat_down]
    exact Tower.Sub.intervalLat_mono _ _ _ ((b.valid.plate s).ram u)

theorem slot_can (w) : (h.slot s).can w = b.span s w := rfl

theorem slot_vol : (h.slot s).obj.vol = s.val.width * b.mass := b.span_vol s

theorem slot_vert (T : D.R) :
    (h.slot s).vert T = b.patch s s ((S.slot s).vert (Op.rename e T)) := rfl

theorem slot_pr (A) :
    (h.slot s).pr A = b.patch s s ((S.slot s).pr A) := by
  change b.patch s s ((S.slot s).act (D.rename e _)) = _
  rw [D.rename_proj]

theorem slot_vert_intervalMap {T : D.R} (k : T.Rat D.n) :
    (h.slot s).vert T = ((S.slot s).vert (Op.rename e T)).intervalMap _ _ _ _
      (h.stable_vLo_vert s k) (h.stable_vHi_vert s k) :=
  Hom.patch_eq _ _

theorem slot_good (U) :
    (h.slot s).Good U ↔ (S.slot s).Good (b.pre s U) := by
  change (b.span s 0).Good U ↔ _
  unfold span
  erw [Bundle.good_interval,S.good_charged]

theorem slot_cal {U} (k : (S.slot s).Cal (b.pre s U)) : (h.slot s).Cal U :=
  h.cal_board s k

end OAI.NumberTheory.ShaFiniteness.FS.Bin.Respects
