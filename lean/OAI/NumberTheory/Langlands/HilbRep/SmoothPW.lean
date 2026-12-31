module

public import OAI.NumberTheory.Langlands.HilbRep.Proj
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTo
public import OAI.NumberTheory.Langlands.SmoothIntegral
import OAI.NumberTheory.Langlands.HilbRep.PeterWeyl
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete

/-!
# Smooth K-finite vectors

We relate K-finiteness for a compact subgroup to the space of smooth vectors.
Convolution operators for the subgroup act on smooth vectors.
Smooth K-finite vectors are dense in smooth vectors;
assuming K-admissibility, all K-finite vectors are smooth.
A dense-range smooth intertwiner passes admissibility forward;
if the target is admissible, every K-finite vector there lifts
to a K-finite vector.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.HilbRep

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (π : HilbRep G)
  (K : Subgroup G) [CompactSpace K]

/-- Compact subgroup integral acting on smooth vectors. -/
def sCompactOp (f : K → ℂ) : π.Smooth →L[ℂ] π.Smooth :=
  Classical.epsilon fun T => ∀ v : π.Smooth, (T v : π) = (π.res K).compactOp f v

/-- Character projection on smooth vectors. -/
def sProj (τ : UDual K) : π.Smooth →L[ℂ] π.Smooth :=
  -- use projWeight definition expanded to keep imports small
  π.sCompactOp K (fun g => τ.dim * (starRingEnd ℂ) (τ.char g))

variable {f : K → ℂ}

lemma sIntegrable_compactOp [MeasurableSpace K] [BorelSpace K] (hf : Continuous f) (v : π.Smooth) :
    π.SIntegrable (haarProb K) (fun g => f g • π.sρ g v) :=
  π.sIntegrable_of_compactSpace (hf.smul ((π.continuous_sρ v).comp continuous_subtype_val))

lemma val_sCompactOp (hf : Continuous f) (v : π.Smooth) :
    (π.sCompactOp K f v : π) = (π.res K).compactOp f v := by
  borelize (↥K)
  refine Classical.epsilon_spec (p := fun T : π.Smooth →L[ℂ] π.Smooth =>
    ∀ v, (T v : π) = (π.res K).compactOp f v) ?_ v
  let L : π.Smooth →L[ℂ] π := ((π.res K).compactOp f).comp π.sVal
  refine π.exists_smooth_lift L (fun w => ?_)
  let x := π.sIntegral (haarProb K) (fun g => f g • π.sρ g w)
  have he : L w = x := by
    change (π.res K).compactOp f w = _
    rw [(π.res K).compactOp_apply hf]
    exact (π.val_sIntegral (π.sIntegrable_compactOp K hf w)).symm
  rw [he]
  exact x.property

lemma sCompactOp_apply [MeasurableSpace K] [BorelSpace K] (hf : Continuous f) (v : π.Smooth) :
    π.sCompactOp K f v = π.sIntegral (haarProb K) (fun g => f g • π.sρ g v) := by
  apply Smooth.ext
  rw [π.val_sCompactOp K hf, (π.res K).compactOp_apply hf,
    π.val_sIntegral (π.sIntegrable_compactOp K hf v)]
  rfl

lemma map_sCompactOp [MeasurableSpace K] [BorelSpace K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hf : Continuous f) (v : π.Smooth) (T : π.Smooth →L[ℂ] E) :
    T (π.sCompactOp K f v) = ∫ g, f g • T (π.sρ g v) ∂haarProb K := by
  rw [π.sCompactOp_apply K hf, π.map_sIntegral (π.sIntegrable_compactOp K hf v)]
  simp only [map_smul]

lemma val_sProj (τ : UDual K) (v : π.Smooth) :
    (π.sProj K τ v : π) = (π.res K).proj τ v :=
  π.val_sCompactOp K τ.continuous_projWeight v

lemma kFinite_sProj (τ : UDual K) (v : π.Smooth) : π.KFinite K (π.sProj K τ v) := by
  rw [π.val_sProj]
  exact (π.res K).proj_mem_finitePart τ v

lemma exists_sum_sProj {v : π.Smooth} (hv : π.KFinite K v) :
    ∃ s : Finset (UDual K), ∑ τ ∈ s, π.sProj K τ v = v := by
  obtain ⟨s, hs⟩ := (π.res K).exists_sum_proj hv
  refine ⟨s, Smooth.ext ?_⟩
  change π.sVal _ = _
  rw [map_sum]
  simp only [sVal_apply, π.val_sProj]
  exact hs

lemma dense_smooth_kFinite : Dense {v : π.Smooth | π.KFinite K v} := by
  let S := (π.res K).finitePart.comap π.sVal.toLinearMap
  intro v
  change v ∈ S.topologicalClosure
  refine mem_closure_of_annihilator S v fun L hz => ?_
  borelize (↥K)
  have hc : Continuous fun g : K => L (π.sρ g v) :=
    L.continuous.comp ((π.continuous_sρ v).comp continuous_subtype_val)
  have hh : L (π.sρ (1 : K) v) = 0 := by
    refine eq_zero_of_integral_matrixWeight hc (fun τ i j => ?_) 1
    have hf := τ.continuous_matrixWeight i j
    refine (π.map_sCompactOp K hf v L).symm.trans ?_
    apply hz
    change (π.sCompactOp K _ v : π) ∈ (π.res K).finitePart
    rw [π.val_sCompactOp K hf]
    exact (π.res K).matrixUnit_mem_finitePart τ i j v
  simpa using hh

lemma exists_smooth_of_kFinite (ha : (π.res K).Admissible) {v : π} (hv : π.KFinite K v) :
    ∃ w : π.Smooth, (w : π) = v := by
  change v ∈ π.sVal.range
  refine ha.finitePart_le (S := π.sVal.range) π.denseRange_sVal ?_ hv
  rintro τ _ ⟨x, rfl⟩
  exact ⟨_, π.val_sProj K τ x⟩

variable {π} {σ : HilbRep G} (T : π.Smooth →L[ℂ] σ.Smooth)
  (hT : ∀ g v, T (π.sρ g v) = σ.sρ g (T v))

include hT

lemma smoothIntertwiner_sProj (τ : UDual K) (v : π.Smooth) :
    T (π.sProj K τ v) = σ.sProj K τ (T v) := by
  borelize (↥K)
  apply Smooth.ext
  change (σ.sVal.comp T) (π.sCompactOp K τ.projWeight v) = _
  rw [π.map_sCompactOp K τ.continuous_projWeight, σ.val_sProj,
    proj_eq, (σ.res K).compactOp_apply τ.continuous_projWeight]
  simp only [ContinuousLinearMap.comp_apply, hT, sVal_apply, val_sρ]
  rfl

lemma smoothIntertwiner_kFinite {v : π.Smooth} (hv : π.KFinite K v) :
    σ.KFinite K (T v) := by
  obtain ⟨s, hs⟩ := π.exists_sum_sProj K hv
  change σ.KFinite K ((σ.sVal.comp T) v)
  rw [← hs, map_sum]
  refine σ.kFinite_sum s fun τ _ => ?_
  rw [ContinuousLinearMap.comp_apply, smoothIntertwiner_sProj K T hT]
  exact σ.kFinite_sProj K τ (T v)

lemma exists_kFinite_preimage (ha : (σ.res K).Admissible) (hd : DenseRange T)
    (v : σ.Smooth) (hv : σ.KFinite K v) :
    ∃ w : π.Smooth, π.KFinite K w ∧ T w = v := by
  let A := (π.res K).finitePart.comap π.sVal.toLinearMap
  let L := σ.sVal.comp T
  have dense : DenseRange L := σ.denseRange_sVal.comp hd σ.sVal.continuous
  suffices (σ.res K).finitePart ≤ A.map L.toLinearMap by
    obtain ⟨w, hw, he⟩ := this hv
    exact ⟨w, hw, Smooth.ext he⟩
  refine (σ.res K).finitePart_le.mpr fun τ x => ?_
  obtain ⟨_, ⟨y, rfl⟩, he⟩ := ha.exists_mem_proj_eq (S := L.range) dense τ x
  refine ⟨π.sProj K τ y, π.kFinite_sProj K τ y, ?_⟩
  change (T _ : σ) = _
  rw [smoothIntertwiner_sProj K T hT, σ.val_sProj]
  exact he

lemma admissible_of_dense_smoothIntertwiner (ha : (π.res K).Admissible)
    (hd : DenseRange T) : (σ.res K).Admissible := by
  intro τ
  let L := σ.sVal.comp T
  have dense : DenseRange L := σ.denseRange_sVal.comp hd σ.sVal.continuous
  have hfg : (π.sProj K τ).range.FG := by
    apply (Submodule.fg_map_iff π.sVal.toLinearMap Smooth.val_injective).mp
    refine (ha.fg_range_proj τ).of_le ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (π.val_sProj K τ x).symm⟩
  let W := (π.sProj K τ).range.map L.toLinearMap
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.mpr (hfg.map _)
  refine Submodule.finiteDimensional_of_le (show ((σ.res K).proj τ).range ≤ W from ?_)
  rintro _ ⟨y, rfl⟩
  change (σ.res K).proj τ y ∈ W
  refine dense.induction_on y
    (W.closed_of_finiteDimensional.preimage ((σ.res K).proj τ).continuous) (fun x => ?_)
  refine ⟨_, ⟨x, rfl⟩, ?_⟩
  change (T (π.sProj K τ x) : σ) = _
  rw [smoothIntertwiner_sProj K T hT, σ.val_sProj]
  rfl

omit hT

lemma SmoothTo.admissible (h : π.SmoothTo σ) (ha : (π.res K).Admissible) :
    (σ.res K).Admissible := by
  obtain ⟨T, hd, hT⟩ := h
  exact admissible_of_dense_smoothIntertwiner K T hT ha hd

end OAI.NumberTheory.Langlands.HilbRep
