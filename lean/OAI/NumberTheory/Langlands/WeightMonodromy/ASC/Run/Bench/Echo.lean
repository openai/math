module

import OAI.NumberTheory.Langlands.PairD1

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Meter
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Optics
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# The returning signal
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}
variable (j : Bench k E q)

public theorem echo_target :
    k.kick ≤ j.echo.pair j.target := by
  rw [echo, Score2.toScore_scale, Score.scale_pair _ _ j.gain_pos.le,
    target, Engine.full, Rack.pair_run]
  unfold Knobs.kick
  exact mul_le_mul
    (div_le_div_of_nonneg_left j.h.l.le j.mass (j.sp.high.mass j.h.toTune))
    j.sp.signal (half_pos j.h.alpha).le j.gain_pos.le

def gap (i : I) : ℝ := E.gap j.D (shot (q i)) j.X (j.Y i)

theorem gap_nonneg (i) : 0 ≤ j.gap i :=
  MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)

variable [Fintype K.G]

theorem gaps : ∑ i, j.gap i ≤ 2*k.allowance / k.area := by
  have miss := (j.flame.mismatch rfl (shot ∘ q) j.Y (j.h.star j.sp.cell)
    (fun _ => rfl) j.off).trans j.allowance
  rw [EReal.coe_le_coe_iff, div_le_iff₀' (by norm_num : (0:ℝ) < 2)] at miss
  rw [le_div_iff₀' j.h.area, Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (j.area i) (j.gap_nonneg i)) miss

theorem pulse (i : I) :
    -(j.gain * (k.loss + 2*k.r * j.gap i)) ≤
      ((j.left i).flag j.echo).pair (j.probe i) := by
  let U := (j.left i).flag (E.full j.D j.X)
  let V := (j.right i).flag (E.full j.D (j.Y i))
  let W := j.probe i
  have v : -k.loss ≤ V.pair W :=
    (j.sent i).trans (beam_pair _ (j.right_rk i) _ _)
  have d : U.d1 V = j.gap i := by
    unfold U V Engine.full
    rw [Beam.flag_run, Beam.flag_run, Rack.d1_run]
    rfl
  have h : |U.pair W - V.pair W| ≤ 2*k.r * U.d1 V :=
    Score2.abs_pair_sub_le_d1 U V (by positivity [j.h.r]) (j.probe_range i)
  rw [d, abs_le] at h
  rw [echo, Beam.flag_scale, Score2.toScore_scale, Score.scale_pair _ _ j.gain_pos.le, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ j.gain_pos.le
  change _ ≤ U.pair W
  linarith only [h.1, v]

public theorem echo_probes :
    -k.drift ≤ ∑ i, ((j.left i).flag j.echo).pair (j.probe i) := by
  apply le_trans _ (Finset.sum_le_sum fun i _ => j.pulse i)
  rw [Finset.sum_neg_distrib, neg_le_neg_iff, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, j.h.card, ← Finset.mul_sum]
  unfold Knobs.drift
  have non : 0 ≤ ∑ i, j.gap i := Finset.sum_nonneg fun i _ => j.gap_nonneg i
  exact mul_le_mul j.gain_le
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left j.gaps (by positivity [j.h.r])))
    (by positivity [j.h.j, j.h.loss, j.h.r]) j.h.scale.le

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
