module

public import OAI.NumberTheory.Langlands.HilbRep.CompactOp
public import OAI.NumberTheory.Langlands.HilbRep.KFinite
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Compact-group averaging

Fixed-vector projection and more generally integrating against
continuous weights. We don't require Hausdorff or countability.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands.HilbRep

open MeasureTheory.Langlands

section Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  (π : HilbRep K) {f : K → ℂ}

lemma integrable_smul_ρ [MeasurableSpace K] [BorelSpace K] (hf : Continuous f) (x : π) :
    Integrable (fun g => f g • π.ρ g x) (haarProb K) :=
  (hf.smul (π.continuous_ρ x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma ρ_compactOp (hf : Continuous f) (g : K) (x : π) :
    π.ρ g (π.compactOp f x) = π.compactOp (fun k => f (g⁻¹ * k)) x := by
  borelize K
  have hf' : Continuous fun k => f (g⁻¹ * k) := hf.comp (continuous_const.mul continuous_id')
  rw [π.compactOp_apply hf, π.compactOp_apply hf',
    ← (π.ρ g).integral_comp_comm (π.integrable_smul_ρ hf x)]
  conv_rhs => rw [← integral_mul_left_eq_self _ g]
  simp only [map_smul, inv_mul_cancel_left, π.ρ_mul]

lemma compactOp_ρ (hf : Continuous f) (g : K) (x : π) :
    π.compactOp f (π.ρ g x) = π.compactOp (fun k => f (k * g⁻¹)) x := by
  borelize K
  have hf' : Continuous fun k => f (k * g⁻¹) := hf.comp (continuous_id'.mul continuous_const)
  rw [π.compactOp_apply hf, π.compactOp_apply hf']
  conv_rhs => rw [← integral_mul_right_eq_self _ g]
  simp only [mul_inv_cancel_right, π.ρ_mul]

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma compactOp_congr (f' : K → ℂ) (h : ∀ g, f g = f' g) (x : π) :
    π.compactOp f x = π.compactOp f' x := by rw [funext h]

lemma compactOp_const_mul (hf : Continuous f) (c : ℂ) (x : π) :
    π.compactOp (fun k => c * f k) x = c • π.compactOp f x := by
  borelize K
  rw [π.compactOp_apply (f := fun k => c * f k) (continuous_const.mul hf), π.compactOp_apply hf]
  simp only [mul_smul, integral_smul]

lemma compactOp_sum {ι : Type*} (s : Finset ι) {f : ι → K → ℂ} (hf : ∀ i ∈ s, Continuous (f i))
    (x : π) :
    π.compactOp (fun k => ∑ i ∈ s, f i k) x = ∑ i ∈ s, π.compactOp (f i) x := by
  borelize K
  rw [π.compactOp_apply (continuous_finsetSum _ hf)]
  simp only [Finset.sum_smul]
  rw [integral_finsetSum _ (fun i hi => π.integrable_smul_ρ (hf i hi) x)]
  exact Finset.sum_congr rfl fun i hi => (π.compactOp_apply (hf i hi) x).symm

lemma compactOp_eq_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (w : ι → K → ℂ)
    (hw : ∀ i ∈ s, Continuous (w i)) (h : ∀ g, f g = ∑ i ∈ s, c i * w i g)
    (x : π) :
    π.compactOp f x = ∑ i ∈ s, c i • π.compactOp (w i) x := by
  rw [π.compactOp_congr _ h, π.compactOp_sum s
    (f := fun i g => c i * w i g) (fun i hi => continuous_const.mul (hw i hi))]
  exact Finset.sum_congr rfl fun i hi => π.compactOp_const_mul (hw i hi) (c i) x

lemma compactOp_mem (hf : Continuous f) {S : Submodule ℂ π} (hc : IsClosed (S : Set π))
    {x : π} (hx : ∀ g, π.ρ g x ∈ S) : π.compactOp f x ∈ S := by
  borelize K
  rw [π.compactOp_apply hf]
  exact (S.restrictScalars ℝ).convex.integral_mem hc
    (Eventually.of_forall fun g => S.smul_mem (f g) (hx g)) (π.integrable_smul_ρ hf x)

lemma compactOp_mem_cyclic (hf : Continuous f) {x : π} (hx : x ∈ π.finitePart) :
    π.compactOp f x ∈ π.cyclic x := by
  have := π.finiteDimensional_cyclic hx
  exact π.compactOp_mem hf (π.cyclic x).closed_of_finiteDimensional (fun g => π.ρ_mem_cyclic g x)

lemma Intertwines.compactOp {π σ : HilbRep K} {F : Type*} [FunLike F π σ]
    [LinearMapClass F ℂ π σ] [ContinuousMapClass F π σ] {T : F} (h : π.Intertwines σ T)
    (hf : Continuous f) (x : π) :
    T (π.compactOp f x) = σ.compactOp f (T x) := by
  borelize K
  rw [π.compactOp_apply hf, σ.compactOp_apply hf]
  let L : π →L[ℂ] σ := ⟨(T : π →ₗ[ℂ] σ), map_continuous T⟩
  refine (L.integral_comp_comm (π.integrable_smul_ρ hf x)).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change T (f g • π.ρ g x) = _
  rw [map_smul, h]

lemma map_compactOp [MeasurableSpace K] [BorelSpace K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (hf : Continuous f) (x : π) (T : π →L[ℂ] E) :
    T (π.compactOp f x) = ∫ g, f g • T (π.ρ g x) ∂haarProb K := by
  rw [π.compactOp_apply hf, ← T.integral_comp_comm (π.integrable_smul_ρ hf x)]
  simp only [map_smul]

lemma inner_compactOp [MeasurableSpace K] [BorelSpace K] (hf : Continuous f) (x y : π) :
    ⟪x, π.compactOp f y⟫_ℂ = ∫ g, f g * ⟪x, π.ρ g y⟫_ℂ ∂haarProb K :=
  π.map_compactOp hf y (innerSL ℂ x)

lemma Unitary.inner_compactOp {π : HilbRep K} (hu : π.Unitary)
    (hf : Continuous f) (x y : π) :
    ⟪π.compactOp f x, y⟫_ℂ =
      ⟪x, π.compactOp (fun g => (starRingEnd ℂ) (f g⁻¹)) y⟫_ℂ := by
  borelize K
  have hc : Continuous fun g => (starRingEnd ℂ) (f g⁻¹) := (hf.comp continuous_inv).star
  rw [← inner_conj_symm, π.inner_compactOp hf, π.inner_compactOp hc, ← integral_conj]
  conv_rhs => rw [← integral_inv_eq_self]
  simp only [map_mul, inner_conj_symm, hu.inner_left, inv_inv]

lemma ρ_avg (g : K) (x : π) : π.ρ g (π.avg x) = π.avg x :=
  π.ρ_compactOp continuous_const g x

lemma avg_ρ (g : K) (x : π) : π.avg (π.ρ g x) = π.avg x :=
  π.compactOp_ρ continuous_const g x

lemma avg_eq_self {x : π} (hx : ∀ g, π.ρ g x = x) : π.avg x = x := by
  borelize K
  rw [π.avg_apply]
  simp [hx]

lemma avg_avg (x : π) : π.avg (π.avg x) = π.avg x :=
  π.avg_eq_self (fun g => π.ρ_avg g x)

lemma avg_mem {S : Submodule ℂ π} (hc : IsClosed (S : Set π))
    {x : π} (hx : ∀ g, π.ρ g x ∈ S) : π.avg x ∈ S :=
  π.compactOp_mem continuous_const hc hx

lemma Intertwines.avg {π σ : HilbRep K} {F : Type*} [FunLike F π σ]
    [LinearMapClass F ℂ π σ] [ContinuousMapClass F π σ] {T : F} (h : π.Intertwines σ T)
    (x : π) : T (π.avg x) = σ.avg (T x) :=
  h.compactOp continuous_const x

lemma norm_avg_le {x : π} {C : ℝ} (h : ∀ g, ‖π.ρ g x‖ ≤ C) : ‖π.avg x‖ ≤ C := by
  borelize K
  rw [π.avg_apply]
  simpa using norm_integral_le_of_norm_le_const (μ := haarProb K) (Eventually.of_forall h)

lemma dist_avg_le {x y : π} {C : ℝ} (h : ∀ g, dist (π.ρ g x) y ≤ C) :
    dist (π.avg x) y ≤ C := by
  borelize K
  have hi : Integrable (fun g => π.ρ g x) (haarProb K) :=
    (π.continuous_ρ x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [dist_eq_norm] at h ⊢
  rw [π.avg_apply]
  simpa [integral_sub hi (integrable_const y)] using
    norm_integral_le_of_norm_le_const (μ := haarProb K) (Eventually.of_forall h)

lemma Unitary.norm_avg_le {π : HilbRep K} (hu : π.Unitary) (x : π) :
    ‖π.avg x‖ ≤ ‖x‖ := π.norm_avg_le (fun g => (hu g x).le)

lemma Unitary.inner_avg {π : HilbRep K} (hu : π.Unitary) (x y : π) :
    ⟪π.avg x, y⟫_ℂ = ⟪x, π.avg y⟫_ℂ := by
  rw [avg, hu.inner_compactOp continuous_const]
  simp only [map_one]

end Compact

section Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] (π : HilbRep G)

lemma isClosed_fixed (K : Subgroup G) : IsClosed (π.fixed K : Set π) := by
  change IsClosed {x | ∀ g ∈ K, π.ρ g x = x}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (π.ρ g).continuous continuous_id

lemma fixed_antitone : Antitone π.fixed := fun _ _ h _ hx g hg => hx g (h hg)

variable [IsTopologicalGroup G] (K : Subgroup G) [CompactSpace K]

lemma avg_mem_fixed (x : π) : (π.res K).avg x ∈ π.fixed K :=
  fun g hg => (π.res K).ρ_avg ⟨g, hg⟩ x

lemma avg_of_mem_fixed {x : π} (hx : x ∈ π.fixed K) : (π.res K).avg x = x :=
  (π.res K).avg_eq_self (fun g => hx g g.property)

lemma avg_eq_self_iff {x : π} : (π.res K).avg x = x ↔ x ∈ π.fixed K :=
  ⟨fun h => h ▸ π.avg_mem_fixed K x, π.avg_of_mem_fixed K⟩

lemma range_avg : (π.res K).avg.range = π.fixed K :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact π.avg_mem_fixed K x)
    (fun x hx => ⟨x, π.avg_of_mem_fixed K hx⟩)

end Subgroup

end OAI.NumberTheory.Langlands.HilbRep
