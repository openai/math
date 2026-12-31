module

import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.Bare

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Sensor
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.LensAge
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Optics for passive measurements
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {S : Static} {A B : Alphabet} {X Y : Screen S}

theorem sum_swap (U V : X.Flag A) : U + V = V + U :=
  Score2.toScore_injective (add_comm U.toScore V.toScore)

section

variable (b : Beam X Y) (hr : ∀ x : X.Cut A, rk (b.cut x) = rk x)

private def exactMap (h : ∀ x : X.Cut A, rk (b.cut x) = rk x) : RankMono (X.Cut A) (Y.Cut A) :=
  ⟨b.cut, b.monotone, b.cut_top _, b.cut_bot _, 1, zero_le_one,
    fun x => by rw [h, one_mul]⟩

include hr

theorem beam_dist (U V : X.Flag A) :
    dist (b.flag U) (b.flag V) ≤ dist U V :=
  ((exactMap b hr).dist_le U V).trans
    (by change √1 * _ ≤ _; rw [Real.sqrt_one, one_mul])

theorem beam_size (U : X.Flag A) : dist (b.flag U) 0 ≤ dist U 0 := by
  simpa only [Beam.flag_zero] using beam_dist b hr U 0

theorem beam_pair (U V : X.Flag A) :
    U.pair V ≤ (b.flag U).pair (b.flag V) := by
  rw [← one_mul (U.pair V)]
  exact (exactMap b hr).pair_le U.l2 V.l2

end

open _root_.MeasureTheory

variable {r : ℝ}

private theorem ramp_pair (hr : 0 ≤ r) (u v : X.Flag A)
    (h : u.pairLaw v = ageLaw.prod v.law) :
    (ramp r u).pair v = 0 := by
  have e : (u.pairGrid v).Realizes (ramp r u) (fun z => r * z.1 + r/2) :=
    ((u.realizes_fst v).scale hr).addConst _
  have hi : Integrable (fun x => x) ageLaw := by
    by_contra hi
    have := integral_undef hi
    rw [int_ageLaw] at this
    norm_num at this
  rw [e.pair (u.realizes_snd v), Score.law_pairGrid, h,
    integral_prod_mul (fun x => r * x + r/2) (fun y => y),
    integral_add (hi.const_mul r) (integrable_const _),
    integral_const_mul, int_ageLaw, integral_const, probReal_univ, one_smul]
  ring

variable {K : Sky} {F : Surface K S} (sl : F.SlotLaw) {W Z : Shape K}
include sl

theorem ramp_right (l : F.LensLaw) {d : Shot} (h : d.On W Z)
    (hr : 0 ≤ r) (U : (F.slot W).Flag A) :
    (ramp r ((F.right d W Z).flag (F.age Z (A := A)))).pair ((F.left d W Z).flag U) = 0 :=
  ramp_pair hr _ _ (l.pairLaw_age_right sl h U)

theorem run_beamed_ramp (b : Beam (F.slot Z) Y) (p : Port A B) (r) :
    Y.run p (ramp r (b.flag (F.age Z))) = ramp r (b.flag (F.age Z)) := by
  rw [run_ramp, ← Beam.flag_run, sl.run_age]

theorem beam_ramp_play (b : Beam (F.slot Z) Y) (r) (U : S.Flag A) :
    b.flag ((F.slot Z).play U + ramp r (F.age Z)) =
      Y.play U + ramp r (b.flag (F.age Z)) := by
  rw [sum_swap, sum_swap (Y.play U)]
  have h := b.flag_add_play (Port.apart_bare (Port.refl A)).symm (ramp r (F.age Z)) U
  rw [Rack.run_refl, Rack.run_refl, run_ramp, sl.run_age,
    flag_ramp, run_beamed_ramp sl] at h
  exact h

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
