module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.SourceAlgebra
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HilbertEnergy
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ClosedEnergy
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Testing comparisons within a representation

The input is a family of smoothed spectral vectors plus a limiting
coefficient functional (`Profile`). To compare their energies it
suffices to compare the limiting functionals on translates of a basis:
Bessel bounds energy sums for the limits, a closed convex hull argument
passes to averages, Parseval sums back up.
-/

open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {Q : Source G} {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]

structure Profile (e : E →L[ℂ] Q.π) (L : ℝ → E →ₗ[ℂ] ℂ) (z : ℕ → ℝ → Q.π) : Prop where
  injective : Function.Injective e
  continuous n : Continuous (z n)
  limit t v : Tendsto (fun n => ⟪z n t, e v⟫_ℂ) atTop (𝓝 (L t v))
  cut : ∃ μ : ℕ → ProbabilityMeasure G,
    (∀ n, ∃ K : Set G, IsCompact K ∧ ∀ᵐ g ∂(μ n : Measure G), g ∈ K) ∧
    (∀ x, Tendsto (fun n => Q.mean (μ n) x) atTop (𝓝 x)) ∧
    ∀ n x, ∃ w, e w = Q.mean (μ n) x ∧ ∀ t, L t w = ⟪z n t, x⟫_ℂ

namespace Profile

variable {e : E →L[ℂ] Q.π} {L L' : ℝ → E →ₗ[ℂ] ℂ} {z z' : ℕ → ℝ → Q.π}
  (h : Profile e L z)

include h

lemma le_zero (h0 : ∀ t v, L t v = 0) (n : ℕ) : (∫⁻ t, ‖z n t‖ₑ ^ 2) ≤ 0 := by
  obtain ⟨_, -, -, he⟩ := h.cut
  have hz t : z n t = 0 := by
    obtain ⟨w, -, hw⟩ := he n (z n t)
    exact inner_self_eq_zero.mp ((hw t).symm.trans (h0 _ _))
  simp [hz]

lemma measurable (v : E) : Measurable fun t => L t v :=
  measurable_of_tendsto_metrizable
    (fun n => ((h.continuous n).inner continuous_const).measurable)
    (tendsto_pi_nhds.mpr fun _ => h.limit _ v)

variable [BorelSpace G] [SecondCountableTopology G]

lemma tendsto : Tendsto (fun n => ∫⁻ t, ‖z n t‖ₑ ^ 2) atTop
    (𝓝 (⨆ n, ∫⁻ t, ‖z n t‖ₑ ^ 2)) := by
  refine tendsto_energy h.continuous fun m t x => ?_
  obtain ⟨μ, -, -, he⟩ := h.cut
  obtain ⟨w, hew, hw⟩ := he m x
  refine ⟨e w, hew.symm ▸ Q.norm_mean_le (μ m) x, ?_⟩
  rw [← hw]
  exact h.limit t w

section

variable [IsUniformAddGroup E] [ContinuousSMul ℝ E] [FirstCountableTopology E]
  [LocallyConvexSpace ℝ E]

private lemma bound_average (n : ℕ) {ι : Type} [Fintype ι]
    (x : ι → Q.π) (v : ι → G → E)
    (he : ∀ i g, e (v i g) = Q.π.ρ g (x i))
    (hc : ∀ i, Continuous (v i))
    (hL : ∀ i, ∀ K : Set G, IsCompact K → ∃ S : Submodule ℂ E, CompleteSpace S ∧
      (∀ t, Continuous fun w : S => L t w) ∧ (∀ g ∈ K, v i g ∈ S))
    {b : ℝ≥0∞} (hb : ∀ g, ∑ i, ∫⁻ t, ‖L t (v i g)‖ₑ ^ 2 ≤ b) :
    ∑ i, ∫⁻ t, ‖⟪z n t, x i⟫_ℂ‖ₑ ^ 2 ≤ b := by
  obtain ⟨μ', hK, -, heq⟩ := h.cut
  let μ := μ' n
  obtain ⟨K, hK, hμ⟩ := hK n
  choose S cmp hS hv using fun i => hL i K hK
  let u (g : K) (i : ι) : S i := ⟨v i g, hv _ _ g.prop⟩
  have hk : IsCompact (Set.range u) :=
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    isCompact_range (continuous_pi fun i => ((hc i).comp continuous_subtype_val).subtype_mk _)
  let l (i : ι) (t : ℝ) : (∀ j, S j) →L[ℂ] ℂ :=
    ContinuousLinearMap.comp ⟨(L t).comp (S i).subtype, hS i t⟩ (.proj i)
  have : ∀ i, FirstCountableTopology (S i) :=
    fun i => inferInstanceAs (FirstCountableTopology (S i : Set E))
  have : ∀ i, IsUniformAddGroup (S i) := fun i => (S i).toAddSubgroup.isUniformAddGroup
  have : ∀ i, ContinuousSMul ℝ (S i) :=
    fun i => inferInstanceAs (ContinuousSMul ℝ ((S i).restrictScalars ℝ))
  have : ∀ i, LocallyConvexSpace ℝ (S i) :=
    fun i => inferInstanceAs (LocallyConvexSpace ℝ ((S i).restrictScalars ℝ))
  obtain ⟨hclosed, hconv⟩ := energy_sublevel volume
    (fun i t => (l i t).restrictScalars ℝ) (fun i y => h.measurable (y i)) b
  let j : (∀ i, S i) →L[ℂ] (ι → Q.π) :=
    ContinuousLinearMap.pi fun i =>
      e.comp ((S i).subtypeL.comp (.proj i))
  let f g i := Q.π.ρ g (x i)
  have hf (i) : Integrable (fun g => f g i) μ := Q.integrable_orbit μ _
  obtain ⟨y, hy, hj⟩ := lift_average (j.restrictScalars ℝ)
    (show Integrable f μ from integrable_pi_iff.mpr hf) hk hconv hclosed
    (by rintro _ ⟨g, rfl⟩; exact hb g)
    (hμ.mono fun g hg => ⟨u ⟨g, hg⟩, ⟨_, rfl⟩, funext (fun i => he i g)⟩)
  have key (i) (t) : ⟪z n t, x i⟫_ℂ = L t (y i) := by
    obtain ⟨w, hw, hw'⟩ := heq n (x i)
    rw [← hw', h.injective (show e w = e (y i) from ?_)]
    rw [hw, Q.mean_apply]
    exact ((congrFun hj i).trans (eval_integral hf i)).symm
  simp only [key]
  exact hy

lemma compare (h' : Profile e L' z') {ι : Type} [Countable ι]
    (x : HilbertBasis ι ℂ Q.π) (v : ι → G → E)
    (he : ∀ i g, e (v i g) = Q.π.ρ g (x i))
    (hc : ∀ i, Continuous (v i))
    (hL : ∀ i, ∀ K : Set G, IsCompact K → ∃ S : Submodule ℂ E, CompleteSpace S ∧
      (∀ t, Continuous fun w : S => L t w) ∧ (∀ g ∈ K, v i g ∈ S))
    (htest : ∀ i g,
      ∫⁻ t, ‖L t (v i g)‖ₑ ^ 2 ≤ ∫⁻ t, ‖L' t (v i g)‖ₑ ^ 2)
    (n : ℕ) :
    ∫⁻ t, ‖z n t‖ₑ ^ 2 ≤ ⨆ m, ∫⁻ t, ‖z' m t‖ₑ ^ 2 := by
  refine energy_le_of_basis x (h.continuous n) fun s =>
    h.bound_average n _ (fun i : s => v i) (fun i => he i) (fun i => hc i)
      (fun i => hL i) (fun g => ?_)
  have hort : Orthonormal ℂ fun i : s => e (v i g) := by
    simp only [he]
    let r : Q.π →ₗᵢ[ℂ] Q.π := ⟨(Q.π.ρ g).toLinearMap, Q.unitary g⟩
    exact ⟨fun i => (r.norm_map _).trans (x.orthonormal.1 _),
      fun _ _ hn => (r.inner_map_map ..).trans (x.orthonormal.2 (Subtype.val_injective.ne hn))⟩
  exact (Finset.sum_le_sum (fun i _ => htest _ g)).trans (sum_energy_le hort h'.continuous
    (fun i => h'.measurable _) (fun i t => h'.limit t _))

end

lemma energy_eq {y : ℝ → Q.π} (hy : ∀ t v, L t v = ⟪y t, e v⟫_ℂ) :
    (⨆ n, ∫⁻ t, ‖z n t‖ₑ ^ 2) = ∫⁻ t, ‖y t‖ₑ ^ 2 := by
  obtain ⟨μ, -, ht, he⟩ := h.cut
  have eq n t x : ⟪z n t, x⟫_ℂ = ⟪y t, Q.mean (μ n) x⟫_ℂ := by
    obtain ⟨w, hw, hw'⟩ := he n x
    rw [← hw', hy, hw]
  apply le_antisymm
  · refine iSup_le fun n => lintegral_mono fun t => pow_le_pow_left' ?_ _
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases (norm_nonneg (z n t)).eq_or_lt with heq | hpos
    · rw [← heq]
      exact norm_nonneg _
    · rw [← mul_le_mul_iff_of_pos_right hpos, ← sq, ← inner_self_eq_norm_sq (𝕜 := ℂ), eq]
      exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (Q.norm_mean_le _ _) (norm_nonneg _)))
  · rw [← h.tendsto.liminf_eq]
    refine le_trans ?_ (lintegral_liminf_le
      (fun n => (h.continuous n).enorm.measurable.pow_const _))
    refine lintegral_mono fun t => enorm_sq_le_liminf le_rfl ?_
    simp only [eq]
    exact tendsto_const_nhds.inner (ht _)

end Profile

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source
