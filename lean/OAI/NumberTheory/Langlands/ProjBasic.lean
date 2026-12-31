module

public import OAI.NumberTheory.Langlands.HilbRep.Proj
public import OAI.NumberTheory.Langlands.HilbRep.HilbRepAverage
import OAI.NumberTheory.Langlands.UDual.Schur
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Matrix units and projections

Schur orthogonality gives the matrix-unit relations; each isotypic
vector is K-finite. For totality see `HilbRep.PeterWeyl`.
No unitarity required (except for the adjoint relations).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K]

namespace UDual

section

variable (τ : UDual K)

/-- Weight for the isotypic projector, wrt Haar probability. -/
def projWeight (g : K) : ℂ := τ.dim * (starRingEnd ℂ) (τ.char g)

/-- Weight for the matrix unit, wrt Haar probability. -/
def matrixWeight (i j : Fin τ.dim) (g : K) : ℂ := τ.dim * (starRingEnd ℂ) (τ.ρ g i j)

lemma continuous_projWeight : Continuous τ.projWeight :=
  continuous_const.mul τ.urep.continuous_char.star

lemma continuous_matrixWeight (i j : Fin τ.dim) : Continuous (τ.matrixWeight i j) :=
  continuous_const.mul (τ.coeff i j).continuous.star

lemma projWeight_eq_sum (g : K) : τ.projWeight g = ∑ i, τ.matrixWeight i i g := by
  rw [projWeight, show τ.char g = ∑ i, τ.ρ g i i from rfl, map_sum, Finset.mul_sum]
  rfl

lemma projWeight_mul_comm (g h : K) : τ.projWeight (g * h) = τ.projWeight (h * g) := by
  unfold projWeight
  rw [show τ.char (g * h) = τ.char (h * g) from τ.urep.char_mul_comm g h]

lemma conj_projWeight_inv (g : K) : (starRingEnd ℂ) (τ.projWeight g⁻¹) = τ.projWeight g := by
  unfold projWeight
  rw [map_mul, map_natCast, starRingEnd_self_apply]
  exact congrArg _ (τ.urep.char_inv g)

lemma conj_matrixWeight_inv (i j : Fin τ.dim) (g : K) :
    (starRingEnd ℂ) (τ.matrixWeight i j g⁻¹) = τ.matrixWeight j i g := by
  unfold matrixWeight
  rw [map_mul, map_natCast, starRingEnd_self_apply,
    show τ.ρ g⁻¹ = (τ.ρ g).conjTranspose from τ.urep.ρ_inv g]
  rfl

lemma matrixWeight_inv_mul (i j : Fin τ.dim) (g h : K) :
    τ.matrixWeight i j (g⁻¹ * h) = ∑ k, τ.ρ g k i * τ.matrixWeight k j h := by
  unfold matrixWeight
  rw [map_mul, Matrix.mul_apply, map_sum, Finset.mul_sum,
    show τ.ρ g⁻¹ = (τ.ρ g).conjTranspose from τ.urep.ρ_inv g]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Matrix.conjTranspose_apply, ← starRingEnd_apply, starRingEnd_self_apply,
    mul_left_comm]

lemma matrixWeight_mul_inv (i j : Fin τ.dim) (g h : K) :
    τ.matrixWeight i j (h * g⁻¹) = ∑ k, τ.ρ g j k * τ.matrixWeight i k h := by
  unfold matrixWeight
  rw [map_mul, Matrix.mul_apply, map_sum, Finset.mul_sum,
    show τ.ρ g⁻¹ = (τ.ρ g).conjTranspose from τ.urep.ρ_inv g]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Matrix.conjTranspose_apply, ← starRingEnd_apply, starRingEnd_self_apply,
    ← mul_assoc, mul_comm]

end

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (τ : UDual K)

private lemma integral_weight_aux (σ : UDual K) (i j : Fin τ.dim) (k l : Fin σ.dim) :
    ∫ g, τ.matrixWeight i j g * σ.ρ g k l ∂haarProb K =
      τ.dim * ∫ g, σ.ρ g k l * (starRingEnd ℂ) (τ.ρ g i j) ∂haarProb K := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [matrixWeight, mul_assoc, mul_comm _ (σ.ρ g k l)]

lemma integral_matrixWeight_mul (i j k l : Fin τ.dim) :
    ∫ g, τ.matrixWeight i j g * τ.ρ g k l ∂haarProb K = if k = i ∧ l = j then 1 else 0 := by
  rw [integral_weight_aux, τ.schur]
  split
  · exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr τ.dim_pos.ne')
  · rw [mul_zero]

lemma integral_matrixWeight_mul_of_ne {τ σ : UDual K} (h : τ ≠ σ)
    (i j : Fin τ.dim) (k l : Fin σ.dim) :
    ∫ g, τ.matrixWeight i j g * σ.ρ g k l ∂haarProb K = 0 := by
  rw [integral_weight_aux, σ.schur_ne τ h.symm, mul_zero]

end UDual

namespace HilbRep

section

variable (π : HilbRep K) (τ : UDual K)

lemma proj_eq : π.proj τ = π.compactOp τ.projWeight := rfl

lemma matrixUnit_eq (i j : Fin τ.dim) :
    π.matrixUnit τ i j = π.compactOp (τ.matrixWeight i j) := rfl

end

variable [IsTopologicalGroup K] [CompactSpace K] (π : HilbRep K) (τ : UDual K)

lemma proj_eq_sum (x : π) : π.proj τ x = ∑ i, π.matrixUnit τ i i x := by
  rw [proj_eq, π.compactOp_congr _ τ.projWeight_eq_sum]
  exact π.compactOp_sum Finset.univ (f := fun i => τ.matrixWeight i i)
    (fun i _ => τ.continuous_matrixWeight i i) x

lemma proj_ρ (g : K) (x : π) : π.proj τ (π.ρ g x) = π.ρ g (π.proj τ x) := by
  rw [proj_eq, π.ρ_compactOp τ.continuous_projWeight, π.compactOp_ρ τ.continuous_projWeight]
  exact π.compactOp_congr _ (fun k => τ.projWeight_mul_comm k g⁻¹) x

lemma intertwines_proj : π.Intertwines π (π.proj τ) := π.proj_ρ τ

lemma stable_range_proj : π.Stable (π.proj τ).range :=
  (π.intertwines_proj τ).stable_range

section Maps

variable {π} {σ : HilbRep K} {F : Type*} [FunLike F π σ] [LinearMapClass F ℂ π σ]
  [ContinuousMapClass F π σ] {T : F}

lemma Intertwines.proj (hT : π.Intertwines σ T) (x : π) :
    T (π.proj τ x) = σ.proj τ (T x) :=
  hT.compactOp τ.continuous_projWeight x

lemma Intertwines.matrixUnit (hT : π.Intertwines σ T) (i j : Fin τ.dim) (x : π) :
    T (π.matrixUnit τ i j x) = σ.matrixUnit τ i j (T x) :=
  hT.compactOp (τ.continuous_matrixWeight i j) x

end Maps

lemma ρ_matrixUnit (i j : Fin τ.dim) (g : K) (x : π) :
    π.ρ g (π.matrixUnit τ i j x) = ∑ k, τ.ρ g k i • π.matrixUnit τ k j x := by
  rw [matrixUnit_eq, π.ρ_compactOp (τ.continuous_matrixWeight i j)]
  exact π.compactOp_eq_sum Finset.univ _ (fun k => τ.matrixWeight k j)
    (fun k _ => τ.continuous_matrixWeight k j) (τ.matrixWeight_inv_mul i j g) x

lemma matrixUnit_ρ (i j : Fin τ.dim) (g : K) (x : π) :
    π.matrixUnit τ i j (π.ρ g x) = ∑ k, τ.ρ g j k • π.matrixUnit τ i k x := by
  rw [matrixUnit_eq, π.compactOp_ρ (τ.continuous_matrixWeight i j)]
  exact π.compactOp_eq_sum Finset.univ _ (fun k => τ.matrixWeight i k)
    (fun k _ => τ.continuous_matrixWeight i k) (τ.matrixWeight_mul_inv i j g) x

lemma compactOp_of_orbit [MeasurableSpace K] [BorelSpace K]
    (l : Fin τ.dim) (x : π) (y : Fin τ.dim → π)
    (h : ∀ g, π.ρ g x = ∑ k, τ.ρ g k l • y k) {f : K → ℂ} (hf : Continuous f) :
    π.compactOp f x = ∑ k, (∫ g, f g * τ.ρ g k l ∂haarProb K) • y k := by
  rw [π.compactOp_apply hf]
  simp only [h, Finset.smul_sum, ← mul_smul]
  rw [integral_finsetSum]
  · simp only [integral_smul_const]
  · intro k _
    exact ((hf.mul (τ.coeff k l).continuous).smul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma matrixUnit_of_orbit (l : Fin τ.dim) (x : π) (y : Fin τ.dim → π)
    (h : ∀ g, π.ρ g x = ∑ k, τ.ρ g k l • y k) (i j : Fin τ.dim) :
    π.matrixUnit τ i j x = if j = l then y i else 0 := by
  borelize K
  rw [matrixUnit_eq, π.compactOp_of_orbit τ l x y h (τ.continuous_matrixWeight i j)]
  simp only [τ.integral_matrixWeight_mul]
  by_cases hl : l = j
  · simp [hl, ite_smul]
  · simp [hl, Ne.symm hl]

lemma matrixUnit_matrixUnit (i j k l : Fin τ.dim) (x : π) :
    π.matrixUnit τ i j (π.matrixUnit τ k l x) =
      if j = k then π.matrixUnit τ i l x else 0 :=
  π.matrixUnit_of_orbit τ k _ (fun m => π.matrixUnit τ m l x)
    (fun g => π.ρ_matrixUnit τ k l g x) i j

lemma matrixUnit_matrixUnit_of_ne {τ σ : UDual K} (h : τ ≠ σ)
    (i j : Fin τ.dim) (k l : Fin σ.dim) (x : π) :
    π.matrixUnit τ i j (π.matrixUnit σ k l x) = 0 := by
  borelize K
  rw [matrixUnit_eq, π.compactOp_of_orbit σ k _ (fun m => π.matrixUnit σ m l x)
    (fun g => π.ρ_matrixUnit σ k l g x) (τ.continuous_matrixWeight i j)]
  simp only [UDual.integral_matrixWeight_mul_of_ne h, zero_smul, Finset.sum_const_zero]

lemma proj_matrixUnit (i j : Fin τ.dim) (x : π) :
    π.proj τ (π.matrixUnit τ i j x) = π.matrixUnit τ i j x := by
  simp [π.proj_eq_sum, π.matrixUnit_matrixUnit]

lemma proj_matrixUnit_of_ne {τ σ : UDual K} (h : τ ≠ σ)
    (i j : Fin σ.dim) (x : π) :
    π.proj τ (π.matrixUnit σ i j x) = 0 := by
  simp only [π.proj_eq_sum, π.matrixUnit_matrixUnit_of_ne h, Finset.sum_const_zero]

lemma matrixUnit_proj (i j : Fin τ.dim) (x : π) :
    π.matrixUnit τ i j (π.proj τ x) = π.matrixUnit τ i j x := by
  rw [← (π.intertwines_proj τ).matrixUnit, π.proj_matrixUnit]

lemma matrixUnit_proj_of_ne {τ σ : UDual K} (h : τ ≠ σ)
    (i j : Fin τ.dim) (x : π) :
    π.matrixUnit τ i j (π.proj σ x) = 0 := by
  rw [← (π.intertwines_proj σ).matrixUnit, π.proj_matrixUnit_of_ne h.symm]

lemma proj_proj (x : π) : π.proj τ (π.proj τ x) = π.proj τ x := by
  rw [π.proj_eq_sum τ x, map_sum]
  simp only [π.proj_matrixUnit]

lemma proj_proj_of_ne {τ σ : UDual K} (h : τ ≠ σ) (x : π) :
    π.proj τ (π.proj σ x) = 0 := by
  rw [π.proj_eq_sum σ x, map_sum]
  simp only [π.proj_matrixUnit_of_ne h, Finset.sum_const_zero]

lemma proj_proj_ite (σ : UDual K) [Decidable (τ = σ)] (x : π) :
    π.proj τ (π.proj σ x) = if τ = σ then π.proj τ x else 0 := by
  split
  · subst σ; exact π.proj_proj τ x
  · exact π.proj_proj_of_ne ‹_› x

lemma mem_range_proj {x : π} : x ∈ (π.proj τ).range ↔ π.proj τ x = x := by
  refine ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨x, rfl⟩
  exact π.proj_proj τ x

lemma isClosed_range_proj : IsClosed ((π.proj τ).range : Set π) := by
  have : ((π.proj τ).range : Set π) = {x | π.proj τ x = x} :=
    Set.ext fun _ => π.mem_range_proj τ
  rw [this]
  exact isClosed_eq (π.proj τ).continuous continuous_id

lemma matrixUnit_mem_finitePart (i j : Fin τ.dim) (x : π) :
    π.matrixUnit τ i j x ∈ π.finitePart := by
  let y (k) := π.matrixUnit τ k j x
  refine π.mem_finitePart_of_mem (Submodule.fg_span (Set.finite_range y)) (fun g => ?_)
  rw [π.ρ_matrixUnit]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

lemma proj_mem_finitePart (x : π) : π.proj τ x ∈ π.finitePart := by
  rw [π.proj_eq_sum]
  exact π.finitePart.sum_mem fun i _ => π.matrixUnit_mem_finitePart τ i i x

lemma range_proj_le_finitePart : (π.proj τ).range ≤ π.finitePart := by
  rintro _ ⟨x, rfl⟩
  exact π.proj_mem_finitePart τ x

lemma proj_mem {S : Submodule ℂ π} (hc : IsClosed (S : Set π))
    {x : π} (hx : ∀ g, π.ρ g x ∈ S) : π.proj τ x ∈ S :=
  π.compactOp_mem τ.continuous_projWeight hc hx

lemma proj_mem_cyclic {x : π} (hx : x ∈ π.finitePart) : π.proj τ x ∈ π.cyclic x :=
  π.compactOp_mem_cyclic τ.continuous_projWeight hx

lemma ρ_proj (g : K) (x : π) :
    π.ρ g (π.proj τ x) = ∑ j, ∑ i, τ.ρ g i j • π.matrixUnit τ i j x := by
  rw [π.proj_eq_sum, map_sum]
  simp only [π.ρ_matrixUnit]

variable {π}

lemma Unitary.inner_proj (hu : π.Unitary) (x y : π) :
    ⟪π.proj τ x, y⟫_ℂ = ⟪x, π.proj τ y⟫_ℂ := by
  rw [proj_eq, hu.inner_compactOp τ.continuous_projWeight,
    π.compactOp_congr _ τ.conj_projWeight_inv]

lemma Unitary.inner_matrixUnit (hu : π.Unitary) (i j : Fin τ.dim) (x y : π) :
    ⟪π.matrixUnit τ i j x, y⟫_ℂ = ⟪x, π.matrixUnit τ j i y⟫_ℂ := by
  rw [matrixUnit_eq, matrixUnit_eq, hu.inner_compactOp (τ.continuous_matrixWeight i j),
    π.compactOp_congr _ (τ.conj_matrixWeight_inv i j)]

lemma Unitary.inner_proj_of_ne (hu : π.Unitary) {τ σ : UDual K} (h : τ ≠ σ) (x y : π) :
    ⟪π.proj τ x, π.proj σ y⟫_ℂ = 0 := by
  rw [hu.inner_proj, π.proj_proj_of_ne h, inner_zero_right]

end HilbRep

end OAI.NumberTheory.Langlands
