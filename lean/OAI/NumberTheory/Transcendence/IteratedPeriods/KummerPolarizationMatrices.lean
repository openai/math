module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerFrames
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs

import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# The Kummer polarization and tensor quotient

The lower unipotent Kummer action preserves a Hermitian pairing. The tensor
quotient is induced by the alternating projection on mixed basis vectors,
which annihilates the infinitesimal diagonal translation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPolarization

open Matrix MumfordTate.Spec
open scoped ComplexConjugate

local notation "ι₂" => Fin 2

def translationGenerator : Mat ι₂ := !![0,0; 1,0]

lemma translationGenerator_sq : translationGenerator ^ 2 = 0 := by
  simp [translationGenerator, pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma exp_translationGenerator (w : ℂ) :
    NormedSpace.exp (w • translationGenerator) = (kummerShear w).val := by
  have s : (w • translationGenerator)^2 = 0 := by rw [smul_pow, translationGenerator_sq, smul_zero]
  rw [Grid.exp_of_pow_zero ℂ s, Finset.sum_range_succ]
  simp [translationGenerator, kummerShear, one_fin_two]

lemma commute_translationGenerator (w : ℂ) : Commute translationGenerator (kummerShear w).val := by
  show _ * _ = _ * _
  simp [translationGenerator, kummerShear]
  funext i; fin_cases i <;> rfl

lemma translationGenerator_mulVec (v : ι₂ → ℂ) : translationGenerator *ᵥ v = ![0, v 0] := by
  funext i; fin_cases i <;> simp [translationGenerator, mulVec, dotProduct, Fin.sum_univ_two]

def pairing : Pairing ι₂ where
  Q := !![0, -Complex.I; Complex.I, 0]
  herm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  isUnit := by
    rw [isUnit_iff_isUnit_det, det_fin_two, isUnit_iff_ne_zero]; simp
  L := 1

lemma pairing_skew : pairing.Skew translationGenerator := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [translationGenerator, pairing, Matrix.mul_apply, Fin.sum_univ_two]

lemma pairing_isom (t : ℤ) : pairing.Isom (kummerShear (t : ℂ)).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kummerShear, pairing, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma pairing_apply (u v : ι₂ → ℂ) :
    pairing.h u v = (conj (u 1) * v 0 - conj (u 0) * v 1) * Complex.I := by
  change pairing.model.h _ _ = _
  rw [Pairing.model_h]
  simp [pairing, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-! ## Projection of tensor product

On basis tensors, e₀⊗e₀ ↦ e₀, e₀⊗e₁ ↦ e₁, e₁⊗e₀ ↦ −e₁, e₁⊗e₁ ↦ 0.
This projection kills the infinitesimal diagonal translation.
-/

open scoped Kronecker

def tensorProjection (R : Type) [CommRing R] : Matrix ι₂ (ι₂ × ι₂) R :=
  .of fun i p => if p.1 = 0 then (1 : Matrix ι₂ ι₂ R) i p.2
    else if p.2 = 0 ∧ i = 1 then -1 else 0

lemma map_tensorProjection {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (tensorProjection R).map f = tensorProjection S := by
  ext i p
  simp [tensorProjection, apply_ite f, Matrix.one_apply]

lemma tensorProjection_surjective {R : Type} [CommRing R] :
    Function.Surjective (tensorProjection R).mulVec := by
  intro v
  refine ⟨fun p => if p.1 = 0 then v p.2 else 0, ?_⟩
  funext i
  simp [tensorProjection, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

lemma tensorProjection_mul {R : Type} [CommRing R] (X : Matrix (ι₂ × ι₂) (ι₂ × ι₂) R) (i p) :
    (tensorProjection R * X) i p = X (0,i) p - if i = 1 then X (1,0) p else 0 := by
  fin_cases i <;>
    simp [tensorProjection, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, sub_eq_add_neg]

lemma tensorProjection_mul_generator :
    tensorProjection ℂ * ((translationGenerator ⊗ₖ 1) + (1 ⊗ₖ translationGenerator)) = 0 := by
  ext i ⟨j,k⟩
  rw [tensorProjection_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [translationGenerator]

lemma tensorProjection_mul_action {R : Type} [CommRing R] (a b : R) :
    tensorProjection R * (!![1,0; 0,a] ⊗ₖ !![1,0; b,a]) = !![1,0; b,a] * tensorProjection R := by
  ext i ⟨j,k⟩
  rw [tensorProjection_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [tensorProjection, Fin.sum_univ_two]

end OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPolarization
