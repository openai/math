module

public import OAI.NumberTheory.Langlands.Tensor.Support.ResultsDefs

/-! Pushforward and bounds. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

lemma compact_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) : ∃ C : ℝ, 0 < C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨c, h⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max 1 c, by positivity, fun x => (h x trivial).trans (le_max_right ..)⟩

lemma compact_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

lemma Shape.cont (s : Shape) : Continuous s.eval := by
  cases s <;> unfold Shape.eval <;> fun_prop

variable {ι : Type*} (T : Tests ι)

lemma mass_nonneg (s : Sample T) (i : ι) : 0 ≤ mass T s i := (s i).mass.coe_nonneg

lemma reading_bound (i : ι) (B : ℝ) :
    ∃ C : ℝ, ∀ s, Cap T B s → |reading T s i| ≤ C := by
  obtain ⟨c, hc, h⟩ := compact_bound (show Continuous (fun x : T.Val i => (x : ℝ))
    from continuous_subtype_val)
  refine ⟨c * B, fun s hs => ?_⟩
  rw [reading, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (.of_forall h)).trans
    (mul_le_mul_of_nonneg_left (hs i) hc.le)

variable {n : ℕ} (L : Fin n → ι) (k : Fin n → Bool)

lemma continuous_tally : Continuous (tally T L k) := by
  apply continuous_finsetSum
  intro a _
  cases k a <;> simp <;> fun_prop

lemma integrable_distribution (s) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (distribution T L k s) :=
  (integrable_map_measure hf.aestronglyMeasurable
    (continuous_tally T L k).aemeasurable).2
    (compact_integrable (hf.comp (continuous_tally ..)))

lemma raw_eq {f : ℝ → ℝ} (hf : Continuous f) (s) :
    raw T L k f s = ∫ x, f (tally T L k x) ∂draws T L s :=
  integral_map (continuous_tally T L k).aemeasurable hf.aestronglyMeasurable

lemma raw_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (s) :
    raw T L k (fun x => f x + g x) s = raw T L k f s + raw T L k g s :=
  integral_add (integrable_distribution _ _ _ _ hf) (integrable_distribution _ _ _ _ hg)

lemma raw_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (s) :
    raw T L k (fun x => f x - g x) s = raw T L k f s - raw T L k g s :=
  integral_sub (integrable_distribution _ _ _ _ hf) (integrable_distribution _ _ _ _ hg)

lemma raw_smul (c : ℝ) (f) (s) :
    raw T L k (fun x => c * f x) s = c * raw T L k f s :=
  integral_const_mul _ _

lemma draws_mass (s) : (draws T L s).real Set.univ = ∏ a, mass T s (L a) := by
  rw [draws, Measure.real, Measure.pi_univ, ENNReal.toReal_prod]
  rfl

lemma observe_total (s) :
    observe T ⟨n, L, k, .total⟩ s = ∏ a, mass T s (L a) := by
  change raw T L k (fun _ => 1) s = _
  rw [raw_eq _ _ _ continuous_const, integral_const, smul_eq_mul, mul_one, draws_mass]

lemma raw_le {B C : ℝ} {s : Sample T} (hs : Cap T B s)
    {f : ℝ → ℝ} (hf : Continuous f) (hC : 0 ≤ C)
    (h : ∀ x, |f (tally T L k x)| ≤ C) :
    |raw T L k f s| ≤ C * |B| ^ n := by
  rw [raw_eq _ _ _ hf, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (.of_forall h)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  rw [draws_mass]
  have : (∏ a, mass T s (L a)) ≤ ∏ _ : Fin n, |B| :=
    prod_le_prod₀ (fun _ _ => mass_nonneg ..) (fun _ _ => (hs _).trans (le_abs_self _))
  simpa using this

lemma observe_bound (B : ℝ) (q : Measurement ι) :
    ∃ C : ℝ, ∀ s, Cap T B s → |observe T q s| ≤ C := by
  obtain ⟨c, hc, h⟩ := compact_bound (q.shape.cont.comp (continuous_tally T q.list q.keep))
  exact ⟨_, fun _ hs => raw_le _ _ _ hs q.shape.cont hc.le h⟩

lemma distribution_empty (L : Fin 0 → ι) (k : Fin 0 → Bool) (s) :
    distribution T L k s = Measure.dirac 0 := by
  have e : tally T L k = fun _ => 0 := by funext; simp [tally]
  rw [distribution, e, Measure.map_const, draws, Measure.pi_univ]
  simp

end OAI.NumberTheory.Langlands.Tensor.Support
