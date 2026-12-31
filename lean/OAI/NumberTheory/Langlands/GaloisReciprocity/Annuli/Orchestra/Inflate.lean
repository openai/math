module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Motor

/-!
# Restriction of scalars in period tensors
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra

open scoped TensorProduct Matrix.Norms.Elementwise
open Paint Reflect Costume Pricing Disc ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt Tube Index Axle

variable {p : ℕ}[Fact p.Prime]
variable {L : Type}[NontriviallyNormedField L][LocalFld L][IsUltrametricDist L][NormedAlgebra ℚ_[p] L]
variable {I : Type}[Fintype I][DecidableEq I]
variable {R S : Type}[CommRing R][CommRing S][Algebra ℚ_[p] R][Algebra ℚ_[p] S]

def leftReg : L →ₐ[ℚ_[p]] Matrix (Q L) (Q L) R :=
  (Algebra.ofId ℚ_[p] R).mapMatrix.comp (reg p L)

def ringReg : L ⊗[ℚ_[p]] R →ₐ[ℚ_[p]] Matrix (Q L) (Q L) R :=
  Algebra.TensorProduct.lift leftReg (IsScalarTower.toAlgHom _ R _) (fun _ y =>
    (Algebra.commutes y _).symm)

lemma ringReg_tmul (x : L) (y : R) (i j) :
    ringReg (x ⊗ₜ[ℚ_[p]] y) i j = reg p L x i j • y := by
  erw [ringReg, Algebra.TensorProduct.lift_tmul, IsScalarTower.coe_toAlgHom',
     ← Algebra.commutes, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul,
     mul_comm, Algebra.smul_def]
  rfl

lemma ringReg_dew (y : R) :
    ringReg (dew ℚ_[p] L y) = algebraMap _ _ y := by
  change ringReg ((1 : L)⊗ₜ[ℚ_[p]] y) = _
  erw [ringReg, Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl

def inflate : Matrix I I (L⊗[ℚ_[p]] R) →ₐ[ℚ_[p]] Matrix (Cells I L) (Cells I L) R :=
  (Matrix.compAlgEquiv ..).toAlgHom.comp ringReg.mapMatrix

lemma inflate_apply (A : Matrix I I (L⊗[ℚ_[p]] R)) (i j) :
    inflate A i j = ringReg (A i.1 j.1) i.2 j.2 := rfl

lemma inflate_left (A : Matrix I I L) :
    inflate (A.map (algebraMap _ (L⊗[ℚ_[p]] R))) = (fine p A).map (algebraMap _ _) := by
  refine Matrix.ext fun i j => ?_
  rw [inflate_apply, Matrix.map_apply, Matrix.map_apply, fine_apply]
  change ringReg (_ ⊗ₜ[ℚ_[p]] (1 : R)) _ _ = _
  rw [ringReg_tmul, Algebra.smul_def, mul_one]; rfl

lemma inflate_dye (f : R →ₐ[ℚ_[p]] S) (A : Matrix I I (L⊗[ℚ_[p]] R)) :
    (inflate A).map f = inflate (A.map (dye L f)) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, inflate_apply, inflate_apply, Matrix.map_apply]
  generalize A i.1 j.1 = z
  induction z with
  | tmul => rw [dye_tmul, ringReg_tmul, ringReg_tmul, map_smul]
  | add _ _ h k => simp only [map_add, Matrix.add_apply, h, k]

lemma inflate_linear (f : R →ₗ[ℚ_[p]] S) (A : Matrix I I (L⊗[ℚ_[p]] R)) :
    (inflate A).map f = inflate (A.map (f.baseChange L)) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, inflate_apply, inflate_apply, Matrix.map_apply]
  generalize A i.1 j.1 = z
  induction z with
  | tmul => rw [LinearMap.baseChange_tmul, ringReg_tmul, ringReg_tmul, map_smul]
  | add _ _ h k => simp only [map_add, Matrix.add_apply, h, k]

lemma inflate_scale (r : R) (A : Matrix I I (L⊗[ℚ_[p]] R)) :
    inflate (dew ℚ_[p] L r • A) = r • inflate A := by
  refine Matrix.ext fun i j => ?_
  rw [inflate_apply, Matrix.smul_apply, smul_eq_mul, map_mul, ringReg_dew,
    ← Algebra.smul_def]
  rfl

lemma inflate_diag (z : I → R) :
    inflate (Matrix.diagonal (fun i => dew ℚ_[p] L (z i))) =
    Matrix.diagonal (fun i => z i.1) := by
  refine Matrix.ext ?_
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [inflate_apply]
  by_cases e : i = j
  · subst j
    dsimp only
    rw [Matrix.diagonal_apply_eq, ringReg_dew, Matrix.algebraMap_matrix_apply]
    by_cases k : a = b <;> simp [k]
  · simp [e]

def inflateU : Change I (L⊗[ℚ_[p]] R) →* Change (Cells I L) R :=
  Units.map inflate.toMonoidHom

lemma inflateU_val (A : Change I (L⊗[ℚ_[p]] R)) :
    (inflateU A).val = inflate A.val := rfl

lemma inflateU_block {W : Type} {w : I → W} {A : Change I (L⊗[ℚ_[p]] R)} (h : Block w A) :
    Block (fun i => w i.1) (inflateU A) := by
  constructor <;> intro i j e
  · rw [inflateU_val, inflate_apply, h.front _ _ e, map_zero]; rfl
  · rw [← map_inv, inflateU_val, inflate_apply, h.rear _ _ e, map_zero]; rfl

variable {N : Type}[NormedCommRing N][NormedAlgebra ℚ_[p] N][NormOneClass N]

private lemma inflate_norm {A : Matrix I I L} (h : ‖A‖ ≤ 1) :
    ‖inflate (A.map (algebraMap _ (L⊗[ℚ_[p]] N)))‖ ≤ 1 := by
  rw [inflate_left]
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  rw [Matrix.map_apply, norm_algebraMap, norm_one, mul_one]
  exact (Matrix.norm_le_iff zero_le_one).mp (fine_norm _ h) _ _

lemma inflateU_safe {A : Change I L} (h : Safe A) :
    Safe (inflateU (cross (algebraMap _ (L⊗[ℚ_[p]] N)) A)) :=
  ⟨inflate_norm h.front, inflate_norm h.rear⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra
