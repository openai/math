module

public import OAI.Optimization.Langlands.Thermal.Rebate
import OAI.Optimization.Langlands.Thermal.Legs.HeatMesh
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exact rebate outside the window; integral rebate bound
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}

theorem Legs.Wins.slide {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F : Legs C L} {z x} (h : F.Wins z x) (v) :
    (F.move v 0).Wins (z + v) x := by
  intro y
  simpa [Legs.move_price] using h y

namespace Fresh

variable {P : Probe.{u} C} {A B : Weather.{u} C} (H : Fresh P A B)

variable {c : ℝ} (hc : 0 < c)
include hc

theorem bot_wins (n) :
    (H.leanLegs c n).Wins (0 + air c n * P.b) ⊥ := by
  refine ((B.bal n).front.slide _).bot_of_le (fun l => ?_)
  have t := H.blow_mono (P.range l).2 c l n
  rw [H.blow_constant hc] at t
  simp only [Legs.move, Legs.shift, zero_div, add_zero]
  exact t

theorem top_wins (n) :
    (H.leanLegs c n).Wins (-(δ n ^ 3) + air c n * -P.b) ⊤ := by
  refine ((B.bal n).back.slide _).top_of_le (fun l => ?_)
  have t := H.blow_mono (P.range l).1 c l n
  rw [H.blow_constant hc] at t
  simp only [Legs.move, Legs.shift, zero_div, add_zero]
  exact t

theorem saving_tail :
    ∀ᶠ n in sky, ∀ z ∉ P.box, H.saving c n z = 0 := by
  have d : Tendsto (fun n => δ n ^ 2) sky (𝓝 0) := by simpa using limδ.pow 2
  filter_upwards [d.eventually (ge_mem_nhds hc)] with n hn
  intro z hz
  have a := air_pos hc n
  have b := P.bpos
  have r : δ n ^ 3 ≤ air c n := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hn (δpos n).le
  obtain ⟨x, h⟩ := (H.leanLegs c n).exists_wins (air c n * z)
  rw [saving, baseline, Climate.tent, ← h.price_eq]
  rcases lt_or_ge z (-(P.b+1)) with lo | lo
  · have w : air c n * z < -(δ n ^ 3) + air c n * -P.b := by
      linarith [mul_lt_mul_of_pos_left lo a]
    rw [top_unique (h.order (H.top_wins hc n) w),
      ite_eq_left (mul_nonpos_of_nonneg_of_nonpos a.le (by linarith)),
      Legs.price_top, sub_self, mul_zero]
  · have hi : P.b + 1 < z := lt_of_not_ge fun e => hz ⟨lo, e⟩
    have w : 0 + air c n * P.b < air c n * z := by
      rw [zero_add]
      exact mul_lt_mul_of_pos_left (by linarith) a
    rw [bot_unique ((H.bot_wins hc n).order h w),
      ite_eq_right (not_le.mpr (mul_pos a (by linarith))),
      Legs.price_bot, sub_self, mul_zero]

def endpoints (c n) :=
  C.r * (H.leanLegs c n).μ none ⊤ + C.θ * (H.leanLegs c n).out ⊤

theorem saving_integrates (n) :
    Integrable (H.saving c n) ∧
      (∫ z, H.saving c n z) =
        C.τ * ((H.endpoints c n - (H.leanLegs c n).heat) / air c n ^ 2) := by
  have i : Integrable (H.baseline c n) := (C.tent_integrates ..).1
  have j := (H.leanLegs c n).integrable_low
  have a := air_pos hc n
  refine ⟨((i.sub j).comp_mul_left' a.ne').const_mul _, ?_⟩
  have e : (∫ z, H.baseline c n z) = H.endpoints c n := by
    rw [baseline, (C.tent_integrates ..).2]
    simp [endpoints]
  unfold saving
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun z =>
      H.baseline c n z - (H.leanLegs c n).low z),
    abs_of_pos (inv_pos.mpr a), smul_eq_mul, integral_sub i j, e, Legs.heat]
  ring

theorem window {f : ℕ → ℝ} {d : ℝ} (h : Tendsto f sky (𝓝 d))
    (lo : ∀ᶠ n in sky, f n ≤ C.τ * ((H.endpoints c n - (H.leanLegs c n).heat) / air c n ^ 2)) :
    d ≤ ∫ z in P.box, (H.pulse.D c P.legs).profit z + min z 0 := by
  rw [H.pulse_D hc]
  let g := fun z => (H.degree hc P.legs).profit z + min z 0
  have k : IsCompact P.box := isCompact_Icc
  have i : Integrable g (volume.restrict P.box) :=
    ((continuous_profit _).add (continuous_id.min continuous_const)).continuousOn.integrableOn_compact k
  have u := (limδ.const_mul (volume.real P.box)).const_add (∫ z in P.box, g z)
  rw [mul_zero, add_zero] at u
  refine ge_of_tendsto' u fun m => le_of_tendsto h ?_
  filter_upwards [lo, H.saving_tail hc, H.saving_le hc (δpos m)] with n b t e
  refine b.trans ?_
  have j : Integrable (fun _ => δ m) (volume.restrict P.box) :=
    continuousOn_const.integrableOn_compact k
  rw [← (H.saving_integrates hc n).2, ← setIntegral_eq_integral_of_forall_compl_eq_zero t,
    ← smul_eq_mul, ← setIntegral_const, ← integral_add i j]
  exact setIntegral_mono_on (H.saving_integrates hc n).1.integrableOn (i.add j)
    k.measurableSet e

end Fresh
end OAI.Optimization.Langlands.Thermal
