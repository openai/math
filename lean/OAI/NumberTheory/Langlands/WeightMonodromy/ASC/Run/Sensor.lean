module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceDrum

import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreBounds

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Readings
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeDepth
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Station sensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

section

variable {S : Static} {A B : Alphabet} {X Y : Screen S} {r : ℝ} {u : X.Flag A}

theorem mean_sum (u v : X.Flag A) : (u+v).mean = u.mean + v.mean :=
  Score.mean_add u.l2.l1 v.l2.l1

/-- Centered ramp built from age. -/
def ramp (r : ℝ) (u : X.Flag A) : X.Flag A :=
  (u.scale r).addConst (r/2)

theorem ramp_range (hr : 0 ≤ r) (hu : X.IsAge u) :
    (ramp r u).InRange (-r) r :=
  ((hu.inRange.scale hr).addConst (r/2)).mono (by linarith) (by linarith)

theorem ramp_mean (hr : 0 ≤ r) (hu : X.IsAge u) :
    (ramp r u).mean = 0 := by
  have e : ramp r u = (u.scale r) + Score2.constant (r/2) :=
    Score2.toScore_injective (Score.addConst_eq_add ..)
  rw [e, mean_sum, Score2.toScore_constant, Score.mean_constant, Rack.rk_top,
    Score2.toScore_scale, Score.mean_scale _ hr, hu.mean]
  ring

theorem run_ramp (p : Port A B) (r) (u : X.Flag A) :
    X.run p (ramp r u) = ramp r (X.run p u) := by simp [ramp]

theorem flag_ramp (b : Beam X Y) (r) (u : X.Flag A) :
    b.flag (ramp r u) = ramp r (b.flag u) := by simp [ramp]

theorem add_ramp_range (hr : 0 ≤ r) (hu : X.IsAge u) {v : X.Flag A} (hv : v.InRange (-r) r) :
    (v + ramp r u).InRange (-(2*r)) (2*r) :=
  (hv.add (ramp_range hr hu)).mono (by linarith) (by linarith)

end

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}

variable [Fintype K.G] (h : Ready k E q) (b : Plate) (s : Side) (i : I)
include h

theorem Ready.panel_sensor (g : K.G) :
    (F.res (b.col_mask s g)).flag (sensor k F P b s i) =
      (F.slot _).play (trim k.r (P.y i g)) + ramp k.r (F.age (b.col s g)) := by
  rw [sensor, panel_wind h.slot, Screen.play_addConst, ramp]
  apply Score2.toScore_injective
  rw [Score2.toScore_add, Score2.toScore_add, Score2.toScore_addConst,
    Score2.toScore_addConst, Score.add_addConst, Score.add_addConst, add_comm]

theorem Ready.sensor_range :
    (sensor k F P b s i).InRange (-(2*k.r)) (2*k.r) := by
  rw [(panels h.slot b s).inRange_iff]
  intro g
  rw [h.panel_sensor]
  exact add_ramp_range h.r.le (h.slot.isAge _)
    (Screen.play_inRange _ (trim_range _ h.r.le))

theorem Ready.sensor_mean :
    (sensor k F P b s i).mean = 0 := by
  rw [(panels h.slot b s).mean_eq]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [h.panel_sensor, mean_sum, ramp_mean h.r.le (h.slot.isAge _),
    Screen.mean_play, (h.trial.sound.env_y i g).mean_trim _ h.r.le]
  simp

theorem Ready.panel_sensor_ge (t) (g : K.G) :
    (F.res (b.col_mask s g)).cut ((sensor k F P b s i).ge t) =
      F.layer _ (reading k.r t (P.y i g)) :=
  panel_ge_wind h.slot b s _ h.r t g

theorem Ready.fee_sensor (hb : Low k b) (lt : b.lo < b.hi) (t : ℝ) :
    E.fee ((sensor k F P b .low i).ge t) ≤ ↑k.sensor := by
  rw [sensor, wind_ge h.slot _ _ _ h.r]
  apply (h.wind.sensor b (hb.ok h.toTune lt) i (hb.wind h.toTune)
    (frac k.r t) (frac_mono h.r.le t) (frac_range _ _)
    (by rw [hb.age]; exact frac_lip h.r t) _ (fun _ => reading_map t h.r.le _)).trans
  rw [EReal.coe_le_coe_iff, h.card, hb.age]
  unfold Knobs.sensor
  gcongr
  · exact h.c.le
  · exact hb.freq.2
  · exact h.j.le
  · exact h.tau.2

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
