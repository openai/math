module

public import OAI.NumberTheory.Langlands.GaussianDefs
import OAI.NumberTheory.Langlands.GaussianPair
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-! # Passing Gaussian pair laws via rectangles of cut ranks -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaussianPair
section
variable {I : Type*} {v w : ℝ} {corr : I → ℝ}
    {m : I → ProbabilityMeasure (ℝ × ℝ)}

private theorem compact (hm : ∀ i, GaussianPair (m i) v w (corr i)) :
    IsCompact (closure (range m)) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk
  · apply (isTightMeasureSet_singleton (μ := gaussianReal 0 v.toNNReal)).subset
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact (hm i).map_fst
  · apply (isTightMeasureSet_singleton (μ := gaussianReal 0 w.toNNReal)).subset
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact (hm i).map_snd

variable {l : Filter I} [l.NeBot] {μ : ProbabilityMeasure (ℝ × ℝ)} {c : ℝ}

private theorem char (hm : ∀ i, GaussianPair (m i) v w (corr i))
    (h : Tendsto m l (𝓝 μ)) (hc : Tendsto corr l (𝓝 c)) (a b : ℝ) :
    μ.toMeasure.map (fun x => a * x.1 + b * x.2) =
      gaussianReal 0 (a^2 * v + b^2 * w + 2*a*b*c).toNNReal := by
  let f (x : ℝ × ℝ) := a * x.1 + b * x.2
  have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (show Continuous f by unfold f; fun_prop)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at h'
  apply Measure.ext_of_charFun
  funext t
  refine tendsto_nhds_unique (f := fun i => charFun ((m i).toMeasure.map f) t) (l := l) ?_ ?_
  · simp_rw [charFun_eq_integral_innerProbChar]
    apply h'
  · simp_rw [f, (hm _).map_linear, charFun_gaussianReal]
    let g (c : ℝ) := Complex.exp ((t : ℂ) * ((0:ℝ) : ℂ) * Complex.I -
      (((a^2*v + b^2*w + 2*a*b*c).toNNReal : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
    exact (show Continuous g by unfold g; fun_prop).continuousAt.tendsto.comp hc

private theorem weak (hm : ∀ i, GaussianPair (m i) v w (corr i))
    (h : Tendsto m l (𝓝 μ)) (hc : Tendsto corr l (𝓝 c)) :
    GaussianPair μ v w c := by
  have hm' := char hm h hc
  have hg : IsGaussian μ.toMeasure := by
    apply isGaussian_of_isGaussian_map
    intro L
    have e : (L : ℝ × ℝ → ℝ) = fun x => L (1, 0) * x.1 + L (0, 1) * x.2 := by
      ext x
      calc
        L x = L (x.1 • (1, (0 : ℝ)) + x.2 • ((0 : ℝ), 1)) := by simp
        _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [e, hm']
    infer_instance
  let f (a b : ℝ) (x : ℝ × ℝ) := a * x.1 + b * x.2
  have mean (a b : ℝ) : ∫ x, f a b x ∂μ.toMeasure = 0 := by
    suffices ∫ x, x ∂(μ.toMeasure.map (f a b)) = 0 by
      rw [integral_map (by unfold f; fun_prop) (by fun_prop)] at this
      exact this
    rw [hm', integral_id_gaussianReal]
  have var (a b : ℝ) :
      variance (f a b) μ = a^2*v + b^2*w + 2*a*b*c := by
    have hn : 0 ≤ a^2*v + b^2*w + 2*a*b*c :=
      ge_of_tendsto' (tendsto_const_nhds.add (hc.const_mul _)) (fun i => (hm i).quadratic_nonneg ..)
    rw [← variance_id_map (by unfold f; fun_prop), hm', variance_id_gaussianReal,
      Real.coe_toNNReal _ hn]
  have sq (a b : ℝ) :=
    (variance_of_integral_eq_zero (by unfold f; fun_prop) (mean a b)).symm.trans (var a b)
  have h' : GaussianPair μ v w (∫ x, x.1 * x.2 ∂μ.toMeasure) :=
    ⟨hg, by simpa [f] using mean 1 0, by simpa [f] using mean 0 1,
      by simpa [f] using sq 1 0, by simpa [f] using sq 0 1, rfl⟩
  have he := (h'.variance_linear 1 1).symm.trans (var 1 1)
  rwa [show (∫ x, x.1 * x.2 ∂μ.toMeasure) = c by linarith] at h'

private theorem rectangles (h : Tendsto m l (𝓝 μ)) {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    (ht : ∀ s t : ℝ, Tendsto (fun i => (m i).toMeasure (Ici s ×ˢ Ici t)) l
      (𝓝 (ν (Ici s ×ˢ Ici t)))) (s t : ℝ) :
    μ.toMeasure (Ici s ×ˢ Ici t) = ν (Ici s ×ˢ Ici t) := by
  apply le_antisymm _ (by
    rw [← (ht s t).limsup_eq]
    exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (isClosed_Ici.prod isClosed_Ici))
  obtain ⟨e, he, he', he''⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let S n := Ici (s - e n) ×ˢ Ici (t - e n)
  suffices μ.toMeasure (Ici s ×ˢ Ici t) ≤ ν (⋂ n, S n) by
    apply this.trans
    apply measure_mono
    intro x hx
    simp only [S, mem_iInter, mem_prod, mem_Ici] at hx
    rw [← sub_zero s, ← sub_zero t]
    exact ⟨le_of_tendsto' (he''.const_sub s) (fun n => (hx n).1),
      le_of_tendsto' (he''.const_sub t) (fun n => (hx n).2)⟩
  have hanti : Antitone S := fun _ _ h => prod_mono
    (Ici_subset_Ici.mpr (sub_le_sub_left (he.antitone h) _))
    (Ici_subset_Ici.mpr (sub_le_sub_left (he.antitone h) _))
  refine ge_of_tendsto' (tendsto_measure_iInter_atTop
    (fun _ => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩) (fun n => ?_)
  let W := Ioi (s - e n) ×ˢ Ioi (t - e n)
  have hlo : Ici s ×ˢ Ici t ⊆ W := fun _ hx => ⟨lt_of_lt_of_le (sub_lt_self s (he' n)) hx.1,
    lt_of_lt_of_le (sub_lt_self t (he' n)) hx.2⟩
  have hhi : W ⊆ S n := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
  apply (measure_mono hlo).trans
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (isOpen_Ioi.prod isOpen_Ioi)).trans
  exact (liminf_le_liminf (Eventually.of_forall fun _ => measure_mono hhi)).trans_eq
    (ht _ _).liminf_eq

end

/-- Pass from tails of Gaussian pairs to the Gaussian pair with limiting moments. -/
public theorem limit_rectangles {I : Type*} {U : Ultrafilter I} {v w c : ℝ} {corr : I → ℝ}
    {ms : I → Measure (ℝ × ℝ)} {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    (hm : ∀ i, GaussianPair (ms i) v w (corr i))
    (hc : Tendsto corr U (𝓝 c))
    (ht : ∀ s t : ℝ, Tendsto (fun i => (ms i).real (Ici s ×ˢ Ici t)) U
      (𝓝 (ν.real (Ici s ×ˢ Ici t)))) :
    GaussianPair ν v w c := by
  let m (i : I) : ProbabilityMeasure (ℝ × ℝ) := ⟨ms i, (hm i).prob⟩
  obtain ⟨μ, _, h⟩ := (compact (m := m) hm).ultrafilter_le_nhds (U.map m)
    (le_principal_iff.mpr (show ∀ᶠ i in (U : Filter I), m i ∈ closure (range m)
      from .of_forall fun i => subset_closure ⟨i, rfl⟩))
  change Tendsto m U (𝓝 μ) at h
  have e : μ.toMeasure = ν := by
    refine Score.measure_ext_Ici_prod (rectangles h (fun s t => ?_))
    have : ∀ i, IsProbabilityMeasure (ms i) := fun i => (hm i).prob
    rw [← ofReal_measureReal (μ := ν)]
    exact (ENNReal.tendsto_ofReal (ht s t)).congr
      (fun _ => ofReal_measureReal (measure_ne_top _ _))
  rw [← e]
  exact weak hm h hc

end OAI.NumberTheory.Langlands.GaussianPair
