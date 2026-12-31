module

public import OAI.NumberTheory.Langlands.Profile.Mean
import OAI.NumberTheory.Langlands.HilbRepIntegral

/-!
# Operations on mean operators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (p q : Profile G) (V : HilbRep (TimeGroup G))

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : TimeGroup G → E}

theorem integrable_smul_continuous (hf : Continuous f) :
    Integrable (fun z => p z • f z) (kappa G) := by
  obtain ⟨C,hC⟩ := p.hasCompactSupport.exists_bound_of_continuousOn hf.continuousOn
  have h : StronglyMeasurable f := by
    borelize E
    rw [stronglyMeasurable_iff_measurable_separable]
    obtain ⟨K,hK,hK'⟩ := isSigmaCompact_range hf
    exact ⟨hf.measurable, hK' ▸ TopologicalSpace.IsSeparable.iUnion fun i => (hK i).isSeparable⟩
  refine (p.integrable.mul_const C).mono'
    (p.measurable.aestronglyMeasurable.smul h.aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [norm_smul, p.norm_apply]
  by_cases hz : p z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (hC z (subset_tsupport _ hz)) (p.nonneg z)

/-- Approximate identity: average a continuous function on a profile whose support
shrinks towards a point. -/
theorem tendsto_mass_inv_integral [CompleteSpace E]
    {ι : Type*} {l : Filter ι} (P : ι → Profile G) (a : TimeGroup G)
    (hp : ∀ᶠ i in l, 0 < (P i).mass)
    (hs : ∀ U ∈ 𝓝 a, ∀ᶠ i in l, Function.support (P i) ⊆ U)
    (hf : Continuous f) :
    Tendsto (fun i => (P i).mass⁻¹ • ∫ z, P i z • f z ∂kappa G) l (𝓝 (f a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp, hs _ (hf.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (f a) (half_pos hε)))] with i hi hs'
  have he : ‖(∫ z, P i z • f z ∂kappa G) - (P i).mass • f a‖ ≤ (P i).mass * (ε / 2) := by
    unfold mass
    rw [← integral_smul_const, ← integral_sub ((P i).integrable_smul_continuous hf)
      ((P i).integrable_smul_continuous continuous_const), ← integral_mul_const]
    apply norm_integral_le_of_norm_le ((P i).integrable.mul_const _)
    refine .of_forall fun z => ?_
    rw [← smul_sub, norm_smul, norm_apply]
    by_cases hz : P i z = 0
    · simp [hz]
    · have : dist (f z) (f a) < ε / 2 := hs' hz
      rw [dist_eq_norm] at this
      exact mul_le_mul_of_nonneg_left this.le ((P i).nonneg z)
  rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ hi, ← Real.norm_of_nonneg hi.le,
    ← norm_smul, smul_sub]
  simpa [Real.norm_of_nonneg hi.le, hi.ne'] using
    he.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hε) hi)

end Integral

theorem mean_integrable (x : V) :
    Integrable (fun z => p.signal z • V.ρ z⁻¹ x) (kappa G) :=
  p.signal.integrable_smul_continuous ((V.continuous_ρ x).comp continuous_inv)

theorem mean_apply (x : V) :
    p.mean V x = ∫ z, p.signal z • V.ρ z⁻¹ x ∂kappa G :=
  pointInt_apply (T := fun z => p.signal z • V.ρ z⁻¹) (mean_integrable p V) x

theorem mean_apply' (x : V) :
    p.mean V x = ∫ z : TimeGroup G,
      p z • Real.exp (z.1.toAdd / 2) • V.ρ z⁻¹ x ∂kappa G := by
  rw [mean_apply]
  apply integral_congr_ae (.of_forall fun z => ?_)
  simp only [signal_apply, ← mul_smul, mul_comm]

theorem mean_congr {p q : Profile G} (h : (p : TimeGroup G → ℝ) =ᵐ[kappa G] q) :
    p.mean V = q.mean V := by
  apply ContinuousLinearMap.ext; intro x
  rw [mean_apply', mean_apply']
  exact integral_congr_ae (h.mono fun z hz => by simp only [hz])

theorem mean_zero : (0 : Profile G).mean V = 0 := by
  apply ContinuousLinearMap.ext
  intro x; simp [mean_apply']

theorem mean_add : (p + q).mean V = p.mean V + q.mean V := by
  apply ContinuousLinearMap.ext
  intro x
  rw [_root_.add_apply, mean_apply, mean_apply, mean_apply, ← integral_add (p.mean_integrable _ _)
    (q.mean_integrable _ _)]
  simp only [signal_apply, Profile.add_apply, mul_add, add_smul]

theorem mean_smul (c : ℝ≥0) : (c • p).mean V = (c : ℝ) • p.mean V := by
  apply ContinuousLinearMap.ext
  intro x
  rw [_root_.smul_apply, mean_apply', mean_apply', ← integral_smul]
  simp only [Profile.smul_apply, mul_smul]

/-- Mean as a profile-additive map. -/
def meanAdd : Profile G →+ (V →L[ℂ] V) :=
  ⟨⟨fun p => p.mean V, mean_zero V⟩, fun p q => mean_add p q V⟩

theorem mean_sum {ι : Type*} (s : Finset ι) (p : ι → Profile G) :
    (∑ i ∈ s, p i).mean V = ∑ i ∈ s, (p i).mean V :=
  map_sum (meanAdd V) p s

theorem tendsto_mean
    {ι : Type*} {l : Filter ι} (P : ι → Profile G)
    (hp : ∀ᶠ i in l, 0 < (P i).mass)
    (hs : ∀ U ∈ 𝓝 1, ∀ᶠ i in l, Function.support (P i) ⊆ U)
    (x : V) :
    Tendsto (fun i => (P i).mass⁻¹ • (P i).mean V x) l (𝓝 x) := by
  simp_rw [mean_apply']
  have he : Continuous (fun z : TimeGroup G => Real.exp (z.1.toAdd / 2)) := by fun_prop
  have hf : Continuous (fun z : TimeGroup G => Real.exp (z.1.toAdd / 2) • V.ρ z⁻¹ x) :=
    he.smul ((V.continuous_ρ x).comp continuous_inv)
  simpa using tendsto_mass_inv_integral P 1 hp hs hf

end OAI.NumberTheory.Langlands.Profile
