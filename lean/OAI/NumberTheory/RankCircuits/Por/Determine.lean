module

public import OAI.NumberTheory.RankCircuits.Por.Car

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open MeasurableSpace Set Filter Topology

private def events : Set (Set Phase) := {s | ∃ f, PL f ∧ s = f ⁻¹' Iic 0}

private lemma pi : IsPiSystem events := by
  rintro _ ⟨f,p,rfl⟩ _ ⟨g,q,rfl⟩ _
  exact ⟨_,p.sup q,Set.ext fun _ => by simp⟩


private lemma gen : (inferInstance : MeasurableSpace Phase) = generateFrom events := by
  have meas {f} (p : PL f) : Measurable[generateFrom events] f :=
    measurable_of_Iic fun t =>
      measurableSet_generateFrom ⟨_,p.sub (PL.const t),by ext; simp⟩
  apply le_antisymm
  · intro _ h
    exact ((meas PL.first).prodMk (meas PL.second)) h
  · apply generateFrom_le
    rintro _ ⟨f,p,rfl⟩
    exact p.cont.measurable measurableSet_Iic

private def test (f : Label) (n : ℕ) : Label := fun z => max 0 (min 1 (1-n*f z))
private lemma test_pl {f} (p : PL f) (n : ℕ) : PL (test f n) :=
  (PL.const _).sup ((PL.const _).inf ((PL.const _).sub (p.scale _)))
private lemma test_bound (f : Label) n z : test f n z ∈ Icc 0 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

private lemma test_point (f : Label) z :
    Tendsto (fun n => test f n z) atTop (𝓝 ((f ⁻¹' Iic 0).indicator (fun _ => 1) z)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt (f z) 0 with h|h
  · rw [indicator_of_mem (show z ∈ f ⁻¹' Iic 0 from h)]
    filter_upwards with n
    have k := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h
    unfold test
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]

  · rw [indicator_of_notMem (show z ∉ f ⁻¹' Iic 0 from h.not_ge)]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/f z))]
      with n hn
    have k := (div_le_iff₀ h).mp hn
    exact (max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr k))).symm

variable (μ ν : Measure Phase) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma test_lim {f} (p : PL f) :
    Tendsto (fun n => ∫ z, test f n z ∂μ) atTop (𝓝 (μ.real (f ⁻¹' Iic 0))) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => 1)
    (fun n => (test_pl p n).cont.aestronglyMeasurable)
    (integrable_const _)
    (fun n => .of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (test_bound f n z).1]
      exact (test_bound f n z).2)
    (.of_forall (test_point f))
  rwa [integral_indicator (p.cont.measurable measurableSet_Iic),
    setIntegral_const,smul_eq_mul,mul_one] at h

lemma determine (cmp : ∀ f, PL f → (∀ z, f z ∈ Icc 0 1) →
    ∫ z, f z ∂μ ≤ ∫ z, f z ∂ν) : μ = ν := by
  refine ext_of_generate_finite _ gen pi ?_ (by simp)
  rintro _ ⟨f,p,rfl⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply tendsto_nhds_unique (test_lim μ p)
  refine (test_lim ν p).congr (fun n => le_antisymm ?_ (cmp _ (test_pl p n) (test_bound f n)))
  have i (r : Measure Phase) [IsProbabilityMeasure r] : Integrable (test f n) r :=
    Integrable.of_bound (test_pl p n).cont.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (test_bound f n z).1]
      exact (test_bound f n z).2)
  have s := cmp _ ((PL.const 1).sub (test_pl p n)) (fun z =>
    ⟨sub_nonneg.mpr (test_bound f n z).2,sub_le_self _ (test_bound f n z).1⟩)
  rw [integral_sub (integrable_const _) (i μ),integral_sub (integrable_const _) (i ν)] at s
  simp at s
  linarith
