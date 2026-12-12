module

public import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Deviation
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Uniformity
import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Translations
import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Dimension
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Thermal

/-!
# Concentration of thermal volume

Uniform approximation and opposite translation estimates bound the
truncated absolute deviation from the cold volume.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison

open OAI.NumberTheory.Transcendence.PeriodRelations

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical

open ModeTests Presentation Places

private theorem absorb {t d R p e g : ℝ} (ht : 0 < t) (hd : 1 ≤ d)
    (hR : 0 ≤ R) (hp : 0 ≤ p) (he : 0 ≤ e) (hg : 0 < g) :
    d * (t*p + 4*g + t^2/g * Real.log d) + 2 * (d * (t*p)) +
      100*d*(e + R + t) ≤ error t d R p e g := by
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd
  have hlog := Real.log_nonneg hd
  simp only [error, div_eq_mul_inv]
  linarith only [show 0 ≤ d * t * p by positivity, show 0 ≤ d * g by positivity,
    show 0 ≤ d * t^2 * Real.log d * g⁻¹ by positivity,
    show 0 ≤ d * (e + R + t) by positivity]

open ThermalPrice in
private theorem thermalPrice_le {v : Profile} {t : ℝ}
    {X : Type} [Fintype X] [Nonempty X]
    (r : RowTest X) (hs : Score.IsScore r.g.portLayout.net r.score)
    (a : Plane) (w : Sample v t) :
    thermalPrice r a w ≤ coldPrice r v t a + t * Real.log (eu (w.σ ∘ vec r.g.mat)) := by
  have hw : vec (r.eval w.σ).mat =
      Score.weigh t (w.σ ∘ vec r.g.mat) (scaledScore r t) := by
    funext z
    dsimp [vec, Score.weigh, scaledScore]
    rw [RowTest.eval_mat, mul_comm t, mul_div_cancel_right₀ _ w.P.tpos.ne', mul_comm]
  unfold thermalPrice
  rw [hw]
  exact Score.thermal_upper w.friendly (scored r hs _ _) _

theorem DeviationBound.of_estimates (u : TensorBound.Uniform) : DeviationBound := by
  constructor
  intro μ v hv hc t b side X _ r d p e g hd hg hs hr ha hm M
  have hx := (hm 1).card
  have he := (hm 1).err_nonneg
  have hp := ha.nonneg
  have hR := r.g.portLayout.rad_nonneg
  have ht := b.tpos
  have hlog := Real.log_nonneg hd
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd
  cases isEmpty_or_nonempty X
  · simp only [Gen.total_empty, Gen.coldTotal_empty, sub_zero, abs_zero, JointMean.const]
    exact min_le_of_right_le (by unfold error; positivity)
  apply le_trans _ (absorb ht hd hR hp he hg)
  obtain ⟨A, hl, hA, hpA, hu⟩ := scaledThermalPrice_le r b hx ha side (thermalPrice_le r hs)
  apply le_trans _ (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hpA zero_le_two) _) _)
  obtain ⟨B, hb, hB, hbill⟩ := exists_rightInverse_bound r
  refine truncate b (scaledColdPrice r v t side) _ ?_ (scaledThermalPrice r side) _ ?_
    A (fun w => B w.σ) hl (hb.comp _) hA (fun w => hB _) hu
    (2*g) _ (le_mean_of_majorant r hc b hd hg hx hs hr ha side)
    (err := 100*d*(e + r.g.portLayout.rad + t)) (by positivity) ?_ M
  · exact (r.g.tendsto_coldVolume hv (hs.mul t) side).const_mul _
  · exact fun h w => mul_le_mul_of_nonneg_left ((r.eval w.σ).vol_le _ h) (by positivity)
  intro K _
  filter_upwards [u r.g.portLayout X t K ht] with h hh w hw
  obtain ⟨s⟩ := Spectrum.LogSVD.nonempty (r.eval w.σ).surj
  refine hh ⟨t,w.P,side⟩ rfl (r.eval w.σ) rfl s ?_ e d (hm _)
  obtain ⟨hg,N,hi,hn⟩ := hbill w.σ
  exact fun i => (s.abs_pitch_le hg hi hn i).trans hw

end OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison
