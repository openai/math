module
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Bands
public import OAI.NumberTheory.ShaFiniteness.Tape.Section

/-!
# Multiplexed cuts on the tape
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Cutting

open OAI.NumberTheory.RankCircuits NSA Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter
set_option synthInstance.maxSize 4096

variable (u : Cutting)

open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable (C D : u.Channel)

theorem width_slot {w : ℝ} (hw : 0 < w) : ∃ s : u.sq.menu, s.val.width = w :=
  ⟨u.seat { (Stamp.long 0) with
      t := w / (Stamp.long 0).ell
      t_pos := div_pos hw (Stamp.long 0).ell_pos },
    div_mul_cancel₀ w (Stamp.long 0).ell_pos.ne'⟩

theorem critical (s) :
    (u.sq.ev s s.val.width).map (u.fieldCut C s.val.width) = u.sideCut C s := by
  apply eq_of_len_eq (u.eval_fieldCut C s _)
  rw [Hom.len_map_of_injective (u.sq.inj s le_rfl),u.len_fieldCut,u.len_sideCut,
    max_eq_left s.val.width_pos.le]

theorem send_fieldCut {A} (h : C.Wave D A) (k : A.Good u.d.n)
    {w w'} (l : w + A.cost u.d.n ≤ w') :
    (u.sq.send A w w').map (u.fieldCut C w) ≤ u.fieldCut D w' := by
  rcases le_or_gt w' 0 with hw|hw
  · exact (u.sq.bot_V hw _).trans_le bot_le
  obtain ⟨s,rfl⟩ := u.width_slot hw
  rw [← Hom.map_le_map_iff (u.sq.inj s le_rfl), u.critical,
    ← Hom.comp_map,u.sq.ev_send s k l,Hom.comp_map]
  exact (Hom.map_mono _ (u.eval_fieldCut ..)).trans (u.vert_sideCut C D h s)

theorem field_module : u.sq.Module (u.fieldCut C) :=
  fun _ k p _ _ l => u.send_fieldCut C C (C.wave_pure k.rat p.pure) k l

variable [TapeTheory]

def received : u.sq.tape.Cut := u.sq.tape.generic (u.fieldCut C)

theorem act_received {A} (h : C.Wave D A) (k : A.Good u.d.n) :
    (u.sq.tape.act A).map (u.received C) ≤ u.received D :=
  u.sq.tape.generic_map_le k (u.field_module C) le_rfl (fun _ => u.send_fieldCut C D h k le_rfl)

theorem sp_received : u.sq.tape.Sp (u.received C) :=
  fun _ k p => u.act_received C C (C.wave_pure k.rat p) k

theorem len_received : len (u.received C) = sts C.level := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (u.sq.tape.tendsto_generic (u.field_module C)) tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [u.len_fieldCut,max_eq_left hw.le,mul_div_cancel_left₀ _ hw.ne']

theorem sat_received : u.sq.tape.sat (u.received C) = u.fieldCut C := by
  funext w
  rcases le_total w 0 with hw|hw
  · exact (u.sq.bot_V hw _).trans (u.sq.bot_V hw _).symm
  have h := u.sq.tape.le_sat (u.field_module C) (u.deg_fieldCut C) (X := u.received C) le_rfl w
  refine (eq_of_len_eq h (le_antisymm (len_mono h) ?_)).symm
  rw [u.len_fieldCut,max_eq_left hw,← u.len_received]
  exact u.sq.tape.len_sat_le _ hw

theorem cheap_received : u.sq.tape.Cheap (u.received C) := by
  have h w : w * len (u.received C) ≤ len (u.sq.tape.sat (u.received C) w) := by
    rw [u.sat_received,u.len_fieldCut,← u.len_received]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Cut.len_nonneg _)
  have k : u.sq.tape.Small (u.received C) := ⟨0, fun w => by simpa using h w⟩
  exact ⟨k, le_antisymm (ciSup_le fun w => sub_nonpos.mpr (h w)) k.ht_nonneg⟩

theorem frugal_received : u.sq.Frugal u.sq.tape (u.received C) := by
  refine ⟨(u.cheap_received C).small,fun s => ?_⟩
  rw [u.len_received,← u.len_sideCut C s,u.sat_received]
  exact len_mono (iSup_le (u.eval_fieldCut C s))

theorem len_received_inf :
    len (u.received C ⊓ u.received D) =
      sts (ravg fun i => (C.crop 1 i ⊓ D.crop 1 i).dim) := by
  have h := u.sq.tape.len_sat_cheap ((u.cheap_received C).inf (u.cheap_received D)) zero_le_one
  rw [u.sq.tape.sat_inf,u.sat_received,u.sat_received,one_mul] at h
  exact h.symm.trans (u.len_field_inf ..)

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
