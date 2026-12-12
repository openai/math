module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit

/-!
# Measurability of archimedean observations

Even with no restriction on convergence. Routine adapters.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds PeriodBounds.ExactCosts

open scoped EmbeddingLaw OAI.Analysis.Harmonic
open MeasureTheory Filter Topology

variable {J K : Type} [Field K] [Fintype J] {t : ℝ}

theorem Puiseux.measurable_eval (F : Puiseux J K) {Ω : Type*} [MeasurableSpace Ω]
    {σ : Ω → K →+* ℂ} {z : Ω → J → ℂ} (h : ∀ k, Measurable fun x => σ x k) (hz : Measurable z) :
    Measurable fun x => eval (σ x) (z x) F := by
  unfold eval term mon
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_water {X : Type} [Fintype X] {M : PortLayout} {x : Ω → Matrix X M.port ℂ}
    {P : Ω → Thermal t} (hP : Measurable P) (hx : Measurable fun ω => vec (x ω)) (u : ℝ) :
    Measurable fun ω => water .arch (P ω) M (x ω) u := by
  unfold water
  refine Measurable.sub (Measurable.log ?_) measurable_const
  by_cases h : Nonempty X
  · simp_rw [dite_eq_left h]
    exact (Thermal.continuous_ρ continuous_fst _ continuous_snd).measurable.comp
      (hP.prodMk hx)
  · simp_rw [dite_eq_right h]
    exact measurable_const

namespace Test
variable {Q C : Type} [Fintype C] [Nonempty C] [Fintype Q]
    {M : PortLayout} {Y : Finset ℝ} (T : Test M Y Q C J K)

theorem tends_arch (p : Port J K .arch) (w : C → ℂ) (P : Thermal t) (hn : ∀ c, w c ≠ 0) :
    Tendsto (T.fee p w P) atTop (𝓝 (T.vol p w P)) := by
  rw [vol_arch _ _ _ _ hn, fee_arch _ _ _ _ hn]
  exact Schanuel.Presentation.Gen.tends_fee ..

variable {F : Type} [Field F]

theorem measurable_picture (i : K →+* F) (e : J → ℕ+) (S : J → ℝ)
    (w : C → ℂ) (hn : ∀ c, w c ≠ 0) :
    Measurable (T.picture i e S w (t := t)) := by
  unfold picture
  refine measurable_of_tendsto_metrizable' atTop (fun h => ?_)
    (tendsto_pi_nhds.mpr (fun z => T.tends_arch _ w z.1.2 hn))
  refine measurable_water (measurable_fst.snd) (Measurable.of_eval fun ⟨x,y⟩ => ?_) h
  unfold vec run
  by_cases sync : ∃ c, y.1 = fun _ => c
  · rcases y with ⟨y,z⟩
    obtain ⟨c,hc⟩ := sync
    change y = fun _ => c at hc
    subst y
    simp only [stitch_sync _ _ _ T.nonempty, Matrix.smul_apply]
    refine measurable_const.mul ?_
    simp only [Port.evalM_apply, Port.tinted]
    apply Puiseux.measurable_eval
    · intro k
      exact (show Measurable fun σ : F →+* ℂ => σ (i k) from
          fun s _ => EmbeddingLaw.meas_path (i k) s).comp (measurable_fst.fst)
    · unfold Puiseux.tint
      fun_prop
  · push Not at sync
    simp only [stitch_off _ _ _ _ _ sync]
    exact measurable_const

end Test
end OAI.NumberTheory.Transcendence.VolumeComparison
