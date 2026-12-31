module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge.Return
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Meter
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Heat
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Orthogonal
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Billing
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Shift
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Echo
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Send
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Ready.Ignite
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Discharging the signal

Contradiction for a ready configuration.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}

variable [Fintype K.G]

namespace Bench

variable (j : Bench k E q)

theorem quote_heater (U : (F.slot j.X).Flag P.full)
    (hu : U = j.keep ∨ U = j.keep') (c : ℝ)
    (cost : ↑(-c : ℝ) ≤
      (E.degree j.X).lovasz (trim k.R U) + ↑(k.R * (E.degree j.X).total : ℝ)) :
    j.Quote (trim k.R U) (-(k.rate * c)) := by
  apply Discharge.Quote.single (trim_range _ j.h.rpos.le) cost
  rw [j.keep_target hu, zero_add]
  rw [sub_eq_add_neg]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => j.keep_probe hu i)

theorem quote : j.Quote j.result (k.kick - k.drift - k.rate * k.bill) := by
  have u : j.Quote j.echo (k.kick - k.drift - k.rate * k.power) :=
    .single (j.echo_range.mono (neg_nonpos.mpr j.h.l.le) le_rfl) j.echo_cost
      (sub_le_sub_right (add_le_add j.echo_target j.echo_probes) _)
  have v := j.quote_heater j.keep (Or.inl rfl) _ j.keep_cost
  have w := j.quote_heater j.keep' (Or.inr rfl) _ j.keep'_cost
  unfold Knobs.bill
  rw [mul_add, mul_add, sub_add_eq_sub_sub, sub_eq_add_neg _ (_+_), neg_add]
  exact u.add (v.add w)

theorem opposition :
    ∃ W, Discharge.Joint (fun i => trim k.r (P.z i)) W ∧
      dist (j.target + (F.slot j.X).play (S.run P.dryPort W)) 0 ≤ k.opp := by
  obtain ⟨G, W, coords, sum, -, d⟩ := j.h.trial.sound.inverts k.r j.h.r.le
  refine ⟨W, ⟨G, _, k.r, coords, sum, ?_⟩, ?_⟩
  · exact fun i ω => abs_le.mpr
      ⟨le_max_left _ _, max_le (neg_le_self j.h.r.le) (min_le_right _ _)⟩
  · have pos : 0 ≤ k.opp :=
      add_nonneg j.h.slack (Knobs.tail_pos _ (by norm_num)).le
    apply split_dist (panels j.h.slot j.L .high) pos
    intro g
    rw [target, (j.h.slot.res_exact _).flag_add, Beam.flag_run,
      j.L.flag_display _ _ j.h.slot, Beam.flag_play, Beam.flag_zero,
      ← Screen.play_run, ← Screen.play_add]
    unfold Knobs.opp
    rw [← j.h.card]
    exact (play_size ..).trans (d g)

include j in
theorem discharge (api : Discharge.API) : False := by
  obtain ⟨W, joint, opp⟩ := j.opposition
  have bound := api j.h.area (show 0 < 2*k.r by positivity [j.h.r]) j.safe
    j.left_rk j.pays (fun i => j.probe_range i) j.dry_range joint j.dry_local j.quote
  have main : k.kick - k.drift - k.rate*k.bill ≤ k.norm*k.opp + k.J*k.slack := by
    apply bound.trans
    apply add_le_add
    · exact mul_le_mul j.result_size opp dist_nonneg (dist_nonneg.trans j.result_size)
    · apply (Finset.sum_le_sum (fun i _ => j.shift i)).trans
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, j.h.card]
  apply j.h.margin.not_ge
  unfold Knobs.total
  linarith only [main]

end Bench

/-- Quantitative obstruction to the passive sensor scenario. -/
public theorem Ready.impossible (h : Ready k E q) (api : Discharge.API) : False := by
  obtain ⟨b, D, L, sp⟩ := h.ignite
  exact Bench.discharge ⟨b, D, L, h, sp, h.sent sp⟩ api

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
