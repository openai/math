module

public import OAI.NumberTheory.Langlands.ProjBasic
import OAI.GroupTheory.Langlands.FourierTrig
import OAI.NumberTheory.Langlands.UDual.Schur
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Peter-Weyl on Hilbert representations

Projections separate vectors and have total images. Finite vectors are
exactly finite sums of isotypic ones; in an admissible representation
the image of each projector is exhausted by projecting any dense subspace.

We use Fourier uniqueness from `Compact`, via scalar coefficients.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands.HilbRep

open GroupTheory.Langlands MeasureTheory.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  (π : HilbRep K)

lemma finite_support_proj {x : π} (hx : x ∈ π.finitePart) :
    {τ | π.proj τ x ≠ 0}.Finite := by
  have := π.finiteDimensional_cyclic hx
  let y : {τ // π.proj τ x ≠ 0} → π.cyclic x :=
    fun τ => ⟨π.proj τ x, π.proj_mem_cyclic τ hx⟩
  apply (show LinearIndependent ℂ y → _ from fun h => h.finite)
  rw [linearIndependent_iff']
  intro s c h τ hτ
  replace h := congrArg (π.proj τ) (congrArg (π.cyclic x).subtype h)
  simp only [map_sum, map_smul, map_zero] at h
  rw [Finset.sum_eq_single_of_mem τ hτ] at h
  · change c τ • π.proj τ (π.proj τ x) = 0 at h
    rw [π.proj_proj] at h
    exact (smul_eq_zero.mp h).resolve_right τ.property
  · intro σ _ hστ
    change c σ • π.proj τ (π.proj σ x) = 0
    rw [π.proj_proj_of_ne (fun e => hστ (Subtype.ext e.symm)), smul_zero]

variable [T2Space K]

lemma eq_zero_of_integral_matrixWeight [MeasurableSpace K] [BorelSpace K]
    {f : K → ℂ} (hf : Continuous f)
    (h : ∀ (τ : UDual K) i j, ∫ g, τ.matrixWeight i j g * f g ∂haarProb K = 0) (g : K) :
    f g = 0 := by
  suffices (⟨f, hf⟩ : C(K, ℂ)) = 0 from DFunLike.congr_fun this g
  apply eq_zero_of_fourier_eq_zero
  intro τ
  ext i j
  have hi : Integrable f (haarProb K) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change τ.fourier f i j = 0
  rw [τ.fourier_apply hi]
  apply mul_left_cancel₀ (show (τ.dim : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr τ.dim_pos.ne')
  rw [mul_zero, ← integral_const_mul, ← h τ j i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  rw [mul_comm (f k), ← mul_assoc, UDual.matrixWeight,
    show τ.ρ k⁻¹ = (τ.ρ k).conjTranspose from τ.urep.ρ_inv k]
  rfl

lemma mem_closure_of_matrixUnit {S : Submodule ℂ π} {x : π}
    (hx : ∀ τ i j, π.matrixUnit τ i j x ∈ S) : x ∈ S.topologicalClosure := by
  rw [← S.orthogonal_orthogonal_eq_closure]
  intro y hy
  rw [← π.ρ_one x]
  borelize K
  have hc : Continuous fun g => ⟪y, π.ρ g x⟫_ℂ := continuous_const.inner (π.continuous_ρ x)
  refine eq_zero_of_integral_matrixWeight hc (fun τ i j => ?_) 1
  rw [← π.inner_compactOp (τ.continuous_matrixWeight i j)]
  exact (S.mem_orthogonal' y).mp hy _ (hx τ i j)

lemma dense_finitePart : Dense (π.finitePart : Set π) := fun x =>
  π.mem_closure_of_matrixUnit (fun τ i j => π.matrixUnit_mem_finitePart τ i j x)

lemma eq_zero_of_proj {x : π} (hx : ∀ τ, π.proj τ x = 0) : x = 0 := by
  have hm : ∀ τ i j, π.matrixUnit τ i j x ∈ (⊥ : Submodule ℂ π) := by
    intro τ i j
    rw [← π.matrixUnit_proj, hx, map_zero]
    exact Submodule.zero_mem _
  simpa using π.mem_closure_of_matrixUnit hm

lemma ext_proj {x y : π} (h : ∀ τ, π.proj τ x = π.proj τ y) : x = y :=
  sub_eq_zero.mp (π.eq_zero_of_proj fun τ => by rw [map_sub, h, sub_self])

lemma exists_proj_ne_zero {x : π} (hx : x ≠ 0) : ∃ τ, π.proj τ x ≠ 0 := by
  by_contra! hn
  exact hx (π.eq_zero_of_proj hn)

lemma sum_proj_eq (s : Finset (UDual K)) {x : π} (hx : ∀ τ ∉ s, π.proj τ x = 0) :
    ∑ τ ∈ s, π.proj τ x = x := by
  classical
  refine π.ext_proj (fun τ => ?_)
  simp only [map_sum, π.proj_proj_ite]
  by_cases h : τ ∈ s
  · simp [h]
  · simp [hx τ h]

lemma exists_sum_proj_of_finite {x : π} (h : {τ | π.proj τ x ≠ 0}.Finite) :
    ∃ s : Finset (UDual K), ∑ τ ∈ s, π.proj τ x = x :=
  ⟨h.toFinset, π.sum_proj_eq _ fun _ hx => not_not.mp fun hne =>
    hx ((Set.Finite.mem_toFinset h).mpr hne)⟩

lemma exists_sum_proj {x : π} (hx : x ∈ π.finitePart) :
    ∃ s : Finset (UDual K), ∑ τ ∈ s, π.proj τ x = x :=
  π.exists_sum_proj_of_finite (π.finite_support_proj hx)

lemma mem_finitePart_iff_finite_support {x : π} :
    x ∈ π.finitePart ↔ {τ | π.proj τ x ≠ 0}.Finite := by
  refine ⟨π.finite_support_proj, fun h => ?_⟩
  obtain ⟨s, hs⟩ := π.exists_sum_proj_of_finite h
  rw [← hs]
  exact π.finitePart.sum_mem fun τ _ => π.proj_mem_finitePart τ x

lemma finitePart_le {S : Submodule ℂ π} :
    π.finitePart ≤ S ↔ ∀ τ x, π.proj τ x ∈ S := by
  refine ⟨fun h τ x => h (π.proj_mem_finitePart τ x), fun h x hx => ?_⟩
  obtain ⟨s, hs⟩ := π.exists_sum_proj hx
  rw [← hs]
  exact S.sum_mem fun τ _ => h τ x

lemma finitePart_eq_iSup : π.finitePart = ⨆ τ, (π.proj τ).range := by
  apply le_antisymm
  · exact π.finitePart_le.mpr (fun τ x => (le_iSup (fun τ => (π.proj τ).range) τ) ⟨x, rfl⟩)
  · exact iSup_le π.range_proj_le_finitePart

namespace Admissible

variable {π}

omit [IsTopologicalGroup K] [CompactSpace K] [T2Space K] in
lemma fg_range_proj (h : π.Admissible) (τ : UDual K) : (π.proj τ).range.FG :=
  Module.Finite.iff_fg.mp (h τ)

omit [IsTopologicalGroup K] [CompactSpace K] [T2Space K] in
lemma exists_mem_proj_eq (h : π.Admissible) {S : Submodule ℂ π} (hd : Dense (S : Set π))
    (τ : UDual K) (x : π) : ∃ y ∈ S, π.proj τ y = π.proj τ x := by
  let W := S.map (π.proj τ).toLinearMap
  have : FiniteDimensional ℂ W :=
    Module.Finite.iff_fg.mpr ((h.fg_range_proj τ).of_le (by
      rintro _ ⟨z, _, rfl⟩
      exact ⟨z, rfl⟩))
  change π.proj τ x ∈ W
  exact closure_minimal (t := (π.proj τ) ⁻¹' (W : Set π)) (fun z hz => ⟨z, hz, rfl⟩)
    (W.closed_of_finiteDimensional.preimage (π.proj τ).continuous) (hd x)

lemma finitePart_le (h : π.Admissible) {S : Submodule ℂ π} (hd : Dense (S : Set π))
    (hs : ∀ τ x, x ∈ S → π.proj τ x ∈ S) : π.finitePart ≤ S := by
  refine π.finitePart_le.mpr (fun τ x => ?_)
  obtain ⟨y, hy, he⟩ := h.exists_mem_proj_eq hd τ x
  exact he ▸ hs τ y hy

lemma finitePart_eq (h : π.Admissible) {S : Submodule ℂ π} (hd : Dense (S : Set π))
    (hs : π.Stable S) (hfin : S ≤ π.finitePart) : π.finitePart = S :=
  le_antisymm (h.finitePart_le hd fun τ _ hx =>
    π.cyclic_le_of_stable hs hx (π.proj_mem_cyclic τ (hfin hx))) hfin

lemma exists_fg_of_intertwines (h : π.Admissible) (σ : HilbRep K)
    [FiniteDimensional ℂ σ] (x : σ) :
    ∃ S : Submodule ℂ π, S.FG ∧ ∀ T : σ →ₗ[ℂ] π, σ.Intertwines π T → T x ∈ S := by
  obtain ⟨s, hs⟩ := σ.exists_sum_proj (σ.mem_finitePart_of_finiteDimensional x)
  refine ⟨_, Submodule.fg_biSup s _ (fun τ _ => h.fg_range_proj τ), fun T hT => ?_⟩
  rw [← hs, map_sum]
  refine Submodule.sum_mem _ (fun τ hτ => ?_)
  let L : σ →L[ℂ] π := ⟨T, T.continuous_of_finiteDimensional⟩
  exact (le_iSup₂_of_le τ hτ le_rfl : (π.proj τ).range ≤ ⨆ τ ∈ s, (π.proj τ).range)
    ⟨L x, (Intertwines.proj (T := L) τ hT x).symm⟩

variable {σ : HilbRep K}

omit [T2Space K] in
lemma of_injective (h : π.Admissible) (T : σ →L[ℂ] π) (hT : σ.Intertwines π T)
    (hi : Function.Injective T) : σ.Admissible := by
  intro τ
  apply Module.Finite.iff_fg.mpr
  apply (Submodule.fg_map_iff T.toLinearMap hi).mp
  refine (h.fg_range_proj τ).of_le ?_
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨T x, (hT.proj τ x).symm⟩

omit [T2Space K] in
lemma of_denseRange (h : π.Admissible) (T : π →L[ℂ] σ) (hT : π.Intertwines σ T)
    (hd : DenseRange T) : σ.Admissible := by
  intro τ
  let W := (π.proj τ).range.map T.toLinearMap
  have hw : W.FG := (h.fg_range_proj τ).map _
  have := Module.Finite.iff_fg.mpr hw
  refine Module.Finite.iff_fg.mpr (hw.of_le ?_)
  rintro _ ⟨x, rfl⟩
  exact hd.induction_on x (W.closed_of_finiteDimensional.preimage (σ.proj τ).continuous)
    (fun y => ⟨_, ⟨y, rfl⟩, hT.proj τ y⟩)

end Admissible

omit [T2Space K] in
lemma IsIso.admissible {π σ : HilbRep K} (h : π.IsIso σ) (ha : π.Admissible) :
    σ.Admissible := by
  obtain ⟨e, he⟩ := h
  exact ha.of_injective e.symm.toLinearIsometry.toContinuousLinearMap he.symm e.symm.injective

namespace Unitary

open Filter
variable {π}

omit [T2Space K] in
lemma norm_sum_proj (hu : π.Unitary) (s : Finset (UDual K)) (x : π) :
    ‖∑ τ ∈ s, π.proj τ x‖ ≤ ‖x‖ ∧ ‖x - ∑ τ ∈ s, π.proj τ x‖ ≤ ‖x‖ := by
  classical
  let y := ∑ τ ∈ s, π.proj τ x
  have h : ⟪y, x - y⟫_ℂ = 0 := by
    unfold y
    rw [sum_inner]
    refine Finset.sum_eq_zero (fun τ hτ => ?_)
    rw [hu.inner_proj]
    simp [map_sum, π.proj_proj_ite, hτ]
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [add_sub_cancel] at hh
  change ‖y‖ ≤ ‖x‖ ∧ ‖x - y‖ ≤ ‖x‖
  constructor <;> nlinarith [norm_nonneg x, sq_nonneg ‖y‖, sq_nonneg ‖x - y‖]

omit [T2Space K] in
lemma norm_proj_le (hu : π.Unitary) (τ : UDual K) (x : π) : ‖π.proj τ x‖ ≤ ‖x‖ := by
  simpa using (hu.norm_sum_proj {τ} x).1

lemma hasSum_proj (hu : π.Unitary) (x : π) :
    HasSum (fun τ => π.proj τ x) x := by
  classical
  change Tendsto (fun s => ∑ τ ∈ s, π.proj τ x) atTop _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (π.dense_finitePart x) ε hε
  have hf := π.finite_support_proj hy
  filter_upwards [eventually_ge_atTop hf.toFinset] with s hs
  have he : ∑ τ ∈ s, π.proj τ y = y := π.sum_proj_eq s fun _ hτ => not_not.mp fun hn =>
    hτ (hs ((Set.Finite.mem_toFinset hf).mpr hn))
  have h := (hu.norm_sum_proj s (x - y)).2
  simp only [map_sub, Finset.sum_sub_distrib, he, sub_sub_sub_cancel_right] at h
  rw [dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at hxy
  exact h.trans_lt hxy

lemma hasSum_inner_proj (hu : π.Unitary) (x y : π) :
    HasSum (fun τ => ⟪π.proj τ x, π.proj τ y⟫_ℂ) ⟪x, y⟫_ℂ := by
  simp only [hu.inner_proj, π.proj_proj]
  exact (hu.hasSum_proj y).map (innerSL ℂ x) (innerSL ℂ x).continuous

lemma hasSum_norm_sq_proj (hu : π.Unitary) (x : π) :
    HasSum (fun τ => ‖π.proj τ x‖ ^ 2) (‖x‖ ^ 2) := by
  apply Complex.hasSum_ofReal.mp
  simpa [inner_self_eq_norm_sq_to_K] using hu.hasSum_inner_proj x x

end Unitary

end OAI.NumberTheory.Langlands.HilbRep
