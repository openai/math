/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Leash
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Scaling

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open ScaleSeq Square NSA Growth Igneous Harp Arena Dynamo
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]

/-- Dense loss at the pen. -/
abbrev penLoss (r : Row) := z.harp.dense (pen z.E r)

@[legal] theorem legal_penLoss : Legal z.penLoss := by unfold penLoss; legal

theorem mute_pen (r) : Loss.Mute z.sounds (z.penLoss r) := z.mute_dense _

theorem penLoss_eq (r) : z.penLoss r =
    topS.res (Q 1100) • Loss.rsum (fun i => z.leash (peg z.E r i)) :=
  z.harp.band_pen _ r

theorem band_pen (a : ℝˢ) (r) :
    z.harp.band (topAudible a) (pen z.E r) = z.penLoss r := by
  rw [penLoss_eq]; exact z.harp.band_pen _ _

theorem part_pen (r i) : Loss.Part z.sounds
    (topS.res (Q 1100) • z.leash (peg z.E r i)) (z.penLoss r) := by
  rw [penLoss_eq]
  exact (Loss.part_rsum (fun _ => z.mute_leash _) (by legal) i).smul _

open Tally in
theorem penLoss_zero (r X) : z.penLoss r X = 0 ↔ ∀ i, z.TiltPass (peg z.E r i) X := by
  simp only [← leash_zero_iff]
  constructor
  · intro h i
    have k := (z.part_pen r i).le X
    rw [Loss.smul_apply] at k
    have : 0 < topS.res (Q 1100) := by rtrop
    cash
  · intro h
    rw [penLoss_eq,Loss.smul_apply,Loss.rsum_apply (by legal)]
    refine mul_eq_zero_of_right _ ?_
    focus_sum; exact h

theorem pen_enforce {r L c}
    (h : Loss.Part z.sounds (c • z.penLoss r) L)
    (large : topS.res ((Q 1090)⁻¹) ≤ c)
    (w) {F : Pin → z.Z.Pt} (box : ∀ p, (F p).box rail) :
    z.penLoss r (L.prox w F) = 0 :=
  (z.penLoss_zero ..).mpr fun i =>
    z.tilt_enforce _ (((z.part_pen r i).stretch _ (by rtrop)).trans h) (by rtrop) w box

theorem part_ign (r t) : Loss.Part z.sounds (z.penLoss r) (z.harp.dense (ign z.E r t)) := by
  rw [ign,Instrument.dense,Instrument.band_add]
  exact (z.mute_dense _).inr (z.mute_pen _)

theorem part_flash (r t k) :
    Loss.Part z.sounds (z.penLoss r) (z.harp.dense (flash z.E r t k)) := by
  rw [flash,Instrument.dense,Instrument.band_add]
  exact (z.mute_dense _).inr (z.mute_pen _)

theorem part_proxy (r t) :
    Loss.Part z.sounds (z.penLoss r) (z.harp.dense (proxy z.E r t)) := by
  rw [proxy,Instrument.dense,Instrument.band_add]
  exact (z.mute_dense _).inr (z.mute_pen _)

end OAI.NumberTheory.RankCircuits.Archive
