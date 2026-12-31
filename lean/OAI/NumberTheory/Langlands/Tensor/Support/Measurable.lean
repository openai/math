module

public import OAI.NumberTheory.Langlands.Tensor.Support.ResultsBasic
import OAI.NumberTheory.Langlands.Tensor.Support.Stone

/-! Measurability by separable functions and approximation. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

variable {ι Ω : Type*} [MeasurableSpace Ω] {T : Tests ι}
  (P : Model T Ω) {n : ℕ} (L : Fin n → ι)

lemma Model.meas_read (i : ι) : Measurable fun ω => P.read ω i :=
  P.meas _ _ continuous_subtype_val

private lemma monomial (m : ℕ) (a : Fin m → Fin n) :
    Measurable fun ω =>
      ∫ x, (∏ j, (x (a j) : ℝ)) ∂draws T L (P.sample ω) := by
  let g (i : Fin n) (v : T.Val (L i)) : ℝ := ∏ _j ∈ univ.filter (fun j => a j = i), (v : ℝ)
  have (x : T.Draw L) : (∏ j, (x (a j) : ℝ)) = ∏ i, g i (x i) :=
    (prod_fiberwise' univ a (fun i => (x i : ℝ))).symm
  simp_rw [this, draws, integral_fin_nat_prod_eq_prod g]
  apply Finset.measurable_prod
  intro i _
  apply P.meas
  unfold g; fun_prop

lemma Model.measDraws (f : T.Draw L → ℝ) (hf : Continuous f) :
    Measurable fun ω => ∫ x, f x ∂draws T L (P.sample ω) := by
  let μ (ω : Ω) := draws T L (P.sample ω)
  have approx (ε : ℝ) (hε : 0 < ε) :
      ∃ g : T.Draw L → ℝ, Continuous g ∧
        (Measurable fun ω => ∫ x, g x ∂μ ω) ∧ ∀ x ∈ Set.univ, |g x - f x| ≤ ε := by
    refine stone (fun i x => x i) (by intro; fun_prop) ?_ isCompact_univ
      (fun g => Measurable fun ω => ∫ x, g x ∂μ ω) (monomial P L) ?_ ?_ hf hε
    · intro x y h; exact funext fun i => Subtype.ext (h i)
    · intro g g' c c' h h'
      simp_rw [integral_add (compact_integrable c) (compact_integrable c')]
      exact h.add h'
    · intro a g _ h
      simp_rw [integral_const_mul]
      exact measurable_const.mul h
  obtain ⟨e, -, he, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g c m h using fun k => approx _ (he k)
  apply measurable_of_tendsto_metrizable m
  apply tendsto_pi_nhds.mpr
  intro ω
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun k => e k * (μ ω).real Set.univ)
  · intro k
    rw [← integral_sub (compact_integrable (c k)) (compact_integrable hf)]
    exact norm_integral_le_of_norm_le_const (.of_forall fun x => h k x trivial)
  · simpa using lim.mul_const ((μ ω).real Set.univ)

lemma Model.measObserve (q : Measurement ι) : Measurable fun ω => observe T q (P.sample ω) := by
  simp_rw [observe, raw_eq _ _ _ q.shape.cont]
  exact P.measDraws _ _ (q.shape.cont.comp (continuous_tally ..))

lemma Model.integrableObserve {B : ℝ} (hB : P.capped B) (q : Measurement ι) :
    Integrable (fun ω => observe T q (P.sample ω)) P.law := by
  obtain ⟨C, h⟩ := observe_bound T B q
  exact .of_bound (P.measObserve q).aestronglyMeasurable C (hB.mono fun ω => h _)

end OAI.NumberTheory.Langlands.Tensor.Support
