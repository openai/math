module

import OAI.NumberTheory.Langlands.ScoreCAT

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Glue
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Panels
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette.Latched.Latch
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Fuses

The fuel flags are good perturbations of the static packet.
Fuses give latched drives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}

variable [Fintype K.G]

namespace Ready

variable (h : Ready k E q)
include h

omit [Fintype K.G] in
private theorem latch_depth (g : K.G) (t : ℝ) :
    P.Latched S.screen ((depth k.ℓ t (P.x g)).scale k.ℓ) 1 := by
  have hp := h.l
  have hi := inv_nonneg.mpr hp.le
  have zero := h.trial.sound.latch_zero.scale zero_le_one hi
  have e : (0 : S.Flag P.core).scale k.ℓ⁻¹ = 0 := by
    apply Score2.toScore_injective
    simp
  rw [e] at zero
  have val : P.Latched S.screen (depth k.ℓ t (P.x g)) (k.ℓ⁻¹ * 1) :=
    (zero.constant 0).sup ((((h.trial.sound.latch_x g).addConst (-t)).scale zero_le_one hi).inf
      (zero.constant 1))
  simpa only [mul_one, mul_inv_cancel₀ hp.ne'] using
    val.scale (mul_nonneg hi zero_le_one) hp.le

variable {b : Plate} {D : (F.slot (b.X K .high)).Cut P.core}

private theorem layers_fuel (b : Plate) (t) :
    Layers (fun d => P.Latched S.screen (d.scale k.ℓ) 1)
      ((fuel k F P b).ge t) := by
  refine ⟨_, _, _, b.partition _ _, (fun g => depth k.ℓ t (P.x g)), fun g =>
    ⟨h.sky.col _ _ _, depth_range _ _ _, h.latch_depth g t, ?_⟩⟩
  exact panel_ge_wind h.slot _ _ _ h.l _ _

theorem layers (fuse : Fuse k F P b D) :
    Layers (fun d => P.Latched S.screen (d.scale k.ℓ) 1) D := by
  induction fuse with
  | @start b _ empty =>
    have p : (b.X K .high).Partition Empty.elim := by
      refine ⟨fun i => i.elim, fun i => i.elim, .of_forall fun z => ?_⟩
      simp [thick_apply, empty]
    exact ⟨_,_,_,p,Empty.elim,fun i => i.elim⟩
  | step _ _ _ _ t ext ih =>
    exact (Glue.mk ext rfl rfl).layers h.slot ih (h.layers_fuel _ _)

omit [Fintype K.G] in
private theorem drive_of_layers {p} (hb : High k b) (l : Layers p D) : Drive D := by
  obtain ⟨ι,_,U,part,d,l⟩ := l
  refine ⟨h.sky.regular _ _, hb.short, rfl, _,_,_,part,d, fun i => ?_⟩
  exact ⟨(l i).1, (l i).2.1, trivial, (l i).2.2.2⟩

theorem drive (hb : High k b) (fuse : Fuse k F P b D) : Drive D :=
  h.drive_of_layers hb (h.layers fuse)

theorem drive_fuel (hb : High k b) (t) : Drive ((fuel k F P b).ge t) :=
  h.drive_of_layers hb (h.layers_fuel b t)

variable (b)

theorem x_mean : (b.display F .high P.x).mean = 0 :=
  display_mean h.slot _ _ _ fun g => (h.trial.sound.env_x g).mean

theorem x_size : dist (b.display F .high P.x) 0 ≤ 1 :=
  display_size h.slot _ _ _ zero_le_one fun g => (h.trial.sound.unit_x g).le

theorem x_pair (hb : Cell k b) :
    ((F.slot (b.X K .high)).play P.cold).pair (b.display F .high P.x) = 1 := by
  rw [Score.pair_comm]
  have e : (F.slot (b.X K .high)).rank * 1 = 1 := by
    rw [mul_one]; exact (h.slot.slot_rank _).mpr (hb.pos h.toTune)
  refine Eq.trans (split_pair (panels h.slot b .high) ?_) e
  intro g
  rw [b.flag_display _ _ h.slot, Beam.flag_play, Screen.pair_play,
    h.trial.sound.cold_x]

theorem rough :
    dist (trim k.B (fuel k F P b)) (b.display F .high P.x) ≤ k.roughness := by
  let X := b.X K .high
  let A : (F.slot X).Flag P.core := (F.age X).scale k.ℓ
  let G := b.display F .high P.x
  have err : dist A 0 ≤ k.ℓ := by
    apply size_le A _ h.l.le ((F.slot X).rk_le_one _)
    exact ((h.slot.isAge X).inRange.scale h.l.le).mono
      (by simp) (by simpa using h.l.le)
  calc
    _ ≤ dist (trim k.B (A + G)) (trim k.B G) + dist (trim k.B G) G :=
      dist_triangle _ _ _
    _ ≤ k.ℓ + Knobs.tail k.B 10 := ?_
  apply add_le_add
  · apply (trim_dist ..).trans
    apply le_trans _ err
    simpa using dist_add A G 0 G
  · rw [dist_comm]
    exact display_tail h.slot _ _ _ (Knobs.tail_pos _ (by norm_num)).le fun g =>
      (h.trial.sound.env_x g).tail _ h.b.le

end Ready

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
