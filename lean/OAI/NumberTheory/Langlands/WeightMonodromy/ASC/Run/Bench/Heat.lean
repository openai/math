module

import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.Bare

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Meter
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Optics
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Ready.Fuel
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette.Latched.Latch
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeDepth
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Heating control
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}
variable (j : Bench k E q)

variable [Fintype K.G]

theorem echo_range : j.echo.InRange 0 k.ℓ := by
  have hr := Rack.run_inRange _ P.corePort j.flame.range
  have e := hr.scale j.gain_pos.le
  rw [mul_zero, j.gain_mass] at e
  exact e

private theorem echo_size : dist j.echo 0 ≤ k.ℓ :=
  size_le _ (j.echo_range.mono (neg_nonpos.mpr j.h.l.le) le_rfl)
    j.h.l.le ((F.slot _).rk_le_one _)

omit [Fintype K.G] in
private theorem one {B} (Z : Rack) (U : Z.Flag B) : U.scale 1 = U :=
  Score2.toScore_injective (Score.scale_one ..)

private theorem keep_size : dist j.keep 0 ≤ k.B + 1 := by
  rw [keep, ← Rack.run_zero _ P.corePort, Rack.dist_run, Plate.wind, one]
  apply (size_add ..).trans
  rw [add_comm k.B]
  exact add_le_add
    (size_le _ ((j.h.slot.isAge _).inRange.mono le_rfl zero_le_one)
      zero_le_one ((F.slot _).rk_le_one _))
    (display_size j.h.slot _ _ _ j.h.b.le (fun g => (j.h.trial.sound.env_k g).bound))

omit [Fintype K.G] in
private theorem keep'_size : dist j.keep' 0 ≤ k.B := by
  rw [keep', ← Rack.run_zero _ P.corePort, Rack.dist_run]
  exact (play_size ..).trans j.h.trial.sound.env_k'.bound

theorem raw_size : dist j.raw 0 ≤ k.norm :=
  (size_add ..).trans (add_le_add j.echo_size
    ((size_add ..).trans (add_le_add j.keep_size j.keep'_size)))

theorem result_size : dist j.result 0 ≤ k.norm :=
  (size_add ..).trans (add_le_add j.echo_size
    ((size_add ..).trans (add_le_add
      ((trim_size _ j.h.rpos.le).trans j.keep_size)
      ((trim_size _ j.h.rpos.le).trans j.keep'_size))))

theorem leak : dist j.raw j.result ≤ k.leak := by
  apply (dist_add ..).trans
  rw [dist_self, zero_add]
  apply (dist_add ..).trans
  apply add_le_add
  · rw [keep, ← run_trim, Rack.dist_run, Plate.wind, one]
    let x := j.L.display F .high P.k
    let y := trim (k.R/2) x
    let U := F.age j.X + x
    let V := F.age j.X + y
    have hv : V.InRange (-k.R) k.R :=
      ((j.h.slot.isAge _).inRange.add
        (trim_range _ (half_pos j.h.rpos).le)).mono
          (by linarith only [j.h.cap]) (by linarith only [j.h.cap])
    have d : dist U V ≤ Knobs.tail (k.R/2) k.B := by
      apply (dist_add ..).trans
      rw [dist_self, zero_add]
      exact display_tail j.h.slot _ _ _ (Knobs.tail_pos _ j.h.b).le
        (fun g => (j.h.trial.sound.env_k g).tail _ (half_pos j.h.rpos).le)
    rw [two_mul]
    apply (dist_triangle U V _).trans
    have e := trim_dist U V k.R
    rw [trim_same V hv] at e
    exact add_le_add d ((dist_comm ..).trans_le (e.trans d))
  · rw [keep', ← run_trim, Rack.dist_run, ← play_trim]
    exact (play_dist ..).trans (j.h.trial.sound.env_k'.tail _ j.h.rpos.le)

theorem panel_keep (g : K.G) :
    (j.panel g).flag j.keep =
      (F.slot _).run P.corePort ((F.slot _).play (P.k g) + F.age _) := by
  rw [panel, keep, Beam.flag_run, panel_wind j.h.slot, one, sum_swap (F.age _)]

omit [Fintype K.G] in
theorem panel_keep' (g : K.G) :
    (j.panel g).flag j.keep' =
      (F.slot _).run P.corePort ((F.slot _).play P.k') := by
  rw [keep', Beam.flag_run, Beam.flag_play]

/-- Latch invariance on each payload panel. -/
theorem panel_hook (i : I) (g l : K.G) :
    (F.slot _).run (P.hook i g l).port ((j.panel g).flag j.raw) =
      (j.panel g).flag j.raw := by
  let C := (E.react j.D j.X).scale j.gain
  have ce : j.echo = (F.slot _).run P.corePort C := by
    rw [echo, Engine.full, ← Rack.run_scale]
  have lat : P.Latched (F.slot _) C 1 :=
    j.flame.latch rfl j.mass k.ℓ j.h.l (j.h.layers j.sp.fuse)
  have lat' : P.Latched (F.slot _) ((j.panel g).flag C) 1 := by
    have e := congrArg (j.panel g).flag lat.invariant
    rw [Beam.flag_run, Beam.flag_adjoin] at e
    exact e
  have compat := j.h.trial.sound.compatible _ _ 1 lat' (F.age _) (Port.bare _) i g l
  rw [one, one, j.h.slot.run_age] at compat
  have ex : (j.panel g).Exact := j.h.slot.res_exact _
  rw [raw, ex.flag_add, ex.flag_add, panel_keep, panel_keep', ce, Beam.flag_run,
    ← Rack.run_add, ← Rack.run_add]
  exact compat

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
