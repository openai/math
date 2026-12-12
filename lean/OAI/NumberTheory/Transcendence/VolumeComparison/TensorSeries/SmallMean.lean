module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Small mean

Convenience for recovery estimates. We can pass to limits even on
payment metrics (possibly providing many simultaneous estimates on
typically uncountably many probes). Compare uses of Fatou in
`PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldDistance`, `Arcs.DigitStationary`; adapting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

structure Fund (μ : Measure Ω) (g : Ω → ℝ) (q : ℝ) : Prop where
  clean : 0 ≤ᵐ[μ] g
  integrable : Integrable g μ
  mean : ∫ ω, g ω ∂μ ≤ q

namespace Fund
variable {μ : Measure Ω} {g h : Ω → ℝ} {a b : ℝ}

theorem nonneg (p : Fund μ g a) : 0 ≤ a :=
  (integral_nonneg_of_ae p.clean).trans p.mean

theorem raise (p : Fund μ g a) (hab : a ≤ b) : Fund μ g b :=
  { p with mean := p.mean.trans hab }

theorem const [IsProbabilityMeasure μ] (ha : 0 ≤ a) : Fund μ (fun _ => a) a :=
  ⟨Eventually.of_forall fun _ => ha, integrable_const _, by simp⟩

theorem add (p : Fund μ g a) (q : Fund μ h b) : Fund μ (fun ω => g ω + h ω) (a+b) :=
  ⟨(p.clean.and q.clean).mono fun _ hh => add_nonneg hh.1 hh.2, p.integrable.add q.integrable,
    (integral_add p.integrable q.integrable).le.trans (add_le_add p.mean q.mean)⟩

theorem scale (p : Fund μ g a) (hb : 0 ≤ b) : Fund μ (fun ω => b * g ω) (b*a) :=
  ⟨p.clean.mono fun _ => mul_nonneg hb, p.integrable.const_mul _,
    (integral_const_mul ..).le.trans (mul_le_mul_of_nonneg_left p.mean hb)⟩

theorem div (p : Fund μ g a) (hb : 0 ≤ b) : Fund μ (fun ω => g ω / b) (a/b) := by
  simp_rw [div_eq_inv_mul]
  exact p.scale (inv_nonneg.mpr hb)

theorem mono (p : Fund μ g a) (m : AEMeasurable h μ)
    (q : ∀ᵐ ω ∂μ, 0 ≤ h ω ∧ h ω ≤ g ω) :
    Fund μ h a := by
  have i := p.integrable.mono_nonneg m.aestronglyMeasurable (q.mono fun _ => And.left)
    (q.mono fun _ => And.right)
  exact ⟨q.mono fun _ => And.left, i,
    (integral_mono_ae i p.integrable (q.mono fun _ => And.right)).trans p.mean⟩

theorem comp (p : Fund μ g a) {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {f : Ξ → Ω} (mp : MeasurePreserving f ν μ) :
    Fund ν (fun ξ => g (f ξ)) a := by
  refine ⟨mp.quasiMeasurePreserving.ae p.clean,
    (mp.integrable_comp p.integrable.aestronglyMeasurable).mpr p.integrable, ?_⟩
  rw [← integral_map mp.measurable.aemeasurable, mp.map_eq]
  · exact p.mean
  · rw [mp.map_eq]; exact p.integrable.aestronglyMeasurable

theorem roll {f : ℕ → Ω → ℝ} (p : ∀ n, Fund μ (f n) a) :
    ∃ g, Fund μ g a ∧ ∀ᵐ ω ∂μ, ∀ x, (∀ᶠ n in atTop, x ≤ f n ω) → x ≤ g ω := by
  let b ω := liminf (fun n => ENNReal.ofReal (f n ω)) atTop
  have m n := (p n).integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hm : AEMeasurable b μ := by
    simp only [b, liminf_eq_iSup_iInf_of_nat]
    exact .iSup fun _ => .iInf fun _ => .iInf fun _ => m _
  have h : ∫⁻ ω, b ω ∂μ ≤ ENNReal.ofReal a := by
    refine (lintegral_liminf_le' m).trans
      (liminf_le_of_frequently_le (Eventually.of_forall (fun n => ?_)).frequently)
    rw [← ofReal_integral_eq_lintegral_ofReal (p n).integrable (p n).clean]
    exact ENNReal.ofReal_le_ofReal (p n).mean
  have ht := (h.trans_lt ENNReal.ofReal_lt_top).ne
  have ae := ae_lt_top' hm ht
  refine ⟨_, ⟨Eventually.of_forall fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top hm ht, ?_⟩, ae.mono fun ω hw x hx => ?_⟩
  · rw [integral_toReal hm ae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal (p 0).nonneg).le
  · exact (ENNReal.ofReal_le_iff_le_toReal hw.ne).mp
      (le_liminf_of_le (h := hx.mono fun _ => ENNReal.ofReal_le_ofReal))

end Fund
end OAI.NumberTheory.Transcendence.VolumeComparison
