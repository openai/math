module

public import OAI.Probability.Langlands.CallSecants.CallRep
public import OAI.Analysis.Langlands.ConvexSlope

/-!
# Inverting a call function from its boundary values

The law is Stieltjes measure of the right derivative.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.Probability.Langlands

open Analysis.Langlands

theorem exists_callPayoff {f : ℝ → ℝ} {m d : ℝ} (hf : ConvexOn ℝ univ f)
    (ht : Tendsto f atTop (𝓝 0)) (hb : Tendsto (fun t ↦ f t + m*t) atBot (𝓝 d)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.real univ = m ∧
      Integrable id μ ∧ (∫ x, x ∂μ) = d ∧ callPayoff μ = f := by
  let S := rightSlope.stieltjes hf
  have t : Tendsto S atTop (𝓝 0) := by
    rw [← neg_zero]
    exact rightSlope.tendsto_of_asymptote (d := 0) hf
      (fun _ ↦ tendsto_atTop_add_const_right _ _ tendsto_id) (by simpa)
  have b : Tendsto S atBot (𝓝 (-m)) :=
    rightSlope.tendsto_of_asymptote hf (fun _ ↦ tendsto_atBot_add_const_right _ _ tendsto_id) hb
  have sn (x) : S x ≤ 0 :=
    ge_of_tendsto t ((eventually_ge_atTop x).mono fun _ hy ↦ S.mono hy)
  have mn : -m ≤ 0 := le_of_tendsto' b sn
  let μ := S.measure
  have : IsFiniteMeasure μ := S.isFiniteMeasure b t
  have mass : μ.real univ = m := by
    rw [Measure.real, S.measure_univ b t, ENNReal.toReal_ofReal (by linarith)]
    ring
  have tail (x) : -μ.real (Ioi x) = rightSlope f x := by
    rw [Measure.real, S.measure_Ioi t, ENNReal.toReal_ofReal (sub_nonneg.mpr (sn x)), zero_sub,
      neg_neg]
    rfl
  have c : CallSecants μ f := by
    intro x y _
    rw [tail, tail]
    exact ⟨rightSlope.support hf x y, by linarith [rightSlope.support hf y x]⟩
  exact ⟨μ, this, mass, c.represent ht (by rwa [mass])⟩

lemma tendsto_of_convex_integrable {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) {a : ℝ} (hi : IntegrableOn f (Ioi a)) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h ↦ .of_forall fun x ↦ h.trans_le (hn x), ?_⟩
  intro ε hε
  have ex (x) (hx : a < x) : ∃ y ≥ x, f y < ε := by
    by_contra! h
    have : Integrable (fun _ ↦ ε) (volume.restrict (Ici x)) := by
      apply (hi.mono_set (Ici_subset_Ioi.mpr hx)).integrable.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      rw [Real.norm_of_nonneg hε.le]
      exact h y hy
    have fin := (integrable_const_iff.mp this).resolve_left hε.ne'
    simpa using fin.measure_univ_lt_top
  obtain ⟨x, hx⟩ := exists_gt a
  obtain ⟨y, hy, hy'⟩ := ex x hx
  filter_upwards [eventually_ge_atTop y] with z hz
  obtain ⟨w, hw, hw'⟩ := ex z (hx.trans_le (hy.trans hz))
  exact ((hf.convex_lt ε).ordConnected.out (x := y) (y := w)
    ⟨mem_univ _, hy'⟩ ⟨mem_univ _, hw'⟩ (show z ∈ Icc y w from ⟨hz, hw⟩)).2

end OAI.Probability.Langlands
