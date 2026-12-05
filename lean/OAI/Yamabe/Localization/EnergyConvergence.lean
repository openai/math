module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Filter.Ultrafilter.Basic

namespace OAI

/-!
# Logic of compactness and vanishing energy

Small topological-measure tools for Frontier.
-/

public section

namespace Yamabe.Localization.Seam.Frontier

open Set Filter Topology MeasureTheory

theorem pick_limit {I X : Type*} [TopologicalSpace X]
    {U : Ultrafilter I} {K : Set X} (hc : IsCompact K)
    (f : I → X) (hf : ∀ᶠ i in U, f i ∈ K) :
    ∃ x ∈ K, Tendsto f U (𝓝 x) :=
  hc.ultrafilter_le_nhds' (U.map f) hf

/-- Prove an eventual uniform-in-data property by a hyperfilter argument. The
supply of a counterexample would produce *everywhere* admissible families. -/
theorem eventually_of_uniform {ι α : Type*} {A B : ι → α → Prop}
    {l : Filter ι} [l.IsCountablyGenerated]
    (h : ∀ (d : ℕ → ι) (u : ℕ → α), Tendsto d (hyperfilter ℕ) l →
      (∀ n, A (d n) (u n)) → ∀ᶠ n in (hyperfilter ℕ).toFilter, B (d n) (u n)) :
    ∀ᶠ i in l, ∀ x, A i x → B i x := by
  by_contra! hn
  obtain ⟨d, hd, hbad⟩ := exists_seq_forall_of_frequently hn
  choose u hu hbu using hbad
  obtain ⟨i, hi⟩ := (h d u (hd.mono_left Nat.hyperfilter_le_atTop) hu).exists
  exact hbu i hi

/-- Vanishing of limiting energy density at one point from integral bounds.
Convergence is joint in the parameter and the ambient point, as given by a
smooth family indexed on a cloud. -/
theorem density_zero {X I : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {F : Filter I} [F.NeBot] {ε : I → ℝ} {f : I → X → ℝ} {x : X} {a : ℝ}
    (ha : 0 ≤ a)
    (hlim : Tendsto (Function.uncurry f) (F ×ˢ 𝓝 x) (𝓝 a))
    (hε : Tendsto ε F (𝓝 0))
    (h : ∀ᶠ i in F, Continuous (f i) ∧
      ∀ K, IsCompact K → (∫ y in K, f i y ∂μ) ≤ ε i) :
    a = 0 := by
  by_contra hn
  obtain ⟨c, hc, hca⟩ := exists_between (lt_of_le_of_ne ha (Ne.symm hn))
  obtain ⟨A, hA, U, hU, hAU⟩ := mem_prod_iff.mp (hlim (lt_mem_nhds hca))
  obtain ⟨K, hK, hx, hKU⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  have hμ : 0 < μ.real K := by
    refine ENNReal.toReal_pos ?_ hK.measure_lt_top.ne
    exact ((isOpen_interior.measure_pos μ ⟨x, hx⟩).trans_le
      (measure_mono interior_subset)).ne'
  obtain ⟨i, ⟨hi, hci, hfi⟩, hεi⟩ := (((eventually_mem_set.mpr hA).and h).and
    (hε.eventually (gt_mem_nhds (mul_pos hμ hc)))).exists
  apply hεi.not_ge
  calc
    μ.real K * c = ∫ _ in K, c ∂μ := (setIntegral_const c).symm
    _ ≤ ∫ y in K, f i y ∂μ := by
      apply setIntegral_mono_on (continuousOn_const.integrableOn_compact hK)
        (hci.continuousOn.integrableOn_compact hK) hK.measurableSet
      intro y hy
      have him : (i, y) ∈ A ×ˢ U := ⟨hi, interior_subset (hKU hy)⟩
      exact le_of_lt (hAU him)
    _ ≤ ε i := hfi _ hK

/-- Restrict a continuous nonnegative global density bound. -/
theorem density_restrict {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f g : X → ℝ} {ε : ℝ} {K : Set X}
    (h : (∫ x, f x ∂μ) ≤ ε) (hK : IsCompact K)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (he : EqOn g f K) :
    (∫ x in K, g x ∂μ) ≤ ε := by
  rw [setIntegral_congr_fun hK.measurableSet he]
  refine (setIntegral_le_integral ?_ (.of_forall hn)).trans h
  exact integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

end Yamabe.Localization.Seam.Frontier

end

end OAI
