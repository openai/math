module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PP
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses

/-!
# Absolute p-adic period matrices

`pp.matrix d b` over BDPlus gives PP coordinates of the vectors `d` in
basis `b`. Over BD, in bases, this becomes invertible. For consistency
with §G we also define `pp.period d b : GL` in the opposite direction
(étale to de Rham).
-/

@[expose] public section
noncomputable section

open Module Matrix AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.PP
open Arith.Local

variable (pp : PP) {p : ℕ} [Fact p.Prime] {X : Cell (SchFT (Qpbar p))}
  {i : ℤ} {I J : Type*}

section
variable (d : J → X.HD i) (b : Basis I ℚ_[p] (X.ET p i))

/-- Coordinates of `pp` on `d` in `b`. -/
def matrix : Matrix I J (BDPlus p) :=
  (b.baseChange _).toMatrix (fun j => pp p X i (d j))

lemma matrix_apply (i' j) :
    pp.matrix d b i' j = (b.baseChange _).repr (pp p X i (d j)) i' := rfl

lemma map_matrix : (pp.matrix d b).map (BD.inc p) =
    (b.baseChange _).toMatrix (fun j => pp.full p X i (d j)) := by
  ext i' j
  exact (repr_tensorCoeff ((BD.inc p).restrictScalars ℚ_[p]) b _ i').symm

variable [Fintype I]

lemma expresses_matrix : Expresses (pp.matrix d b)
    (fun j => pp p X i (d j)) (fun k => 1 ⊗ₜ[ℚ_[p]] b k) :=
  (Expresses.basis (b.baseChange (BDPlus p)) _).congr_right (by simp)
lemma eq_sum_matrix (j) : pp p X i (d j) =
    ∑ k, pp.matrix d b k j ⊗ₜ[ℚ_[p]] b k := by
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
    (pp.expresses_matrix d b).eq j

lemma matrix_mulVec [pp.Scalar] [Fintype J] (v : J → Qpbar p) :
    pp.matrix d b *ᵥ (algebraMap _ _ ∘ v) =
      (b.baseChange _).equivFun (pp p X i (∑ j, v j • d j)) := by
  apply (b.baseChange _).equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply]
  simp only [Basis.baseChange_apply]
  rw [← (pp.expresses_matrix d b).mulVec]
  simp only [Function.comp_apply, IsScalarTower.algebraMap_smul, ← pp.linear_apply, map_sum, map_smul]

lemma matrix_mulVec_repr [pp.Scalar] [Fintype J]
    (d : Basis J (Qpbar p) (X.HD i)) (b : Basis I ℚ_[p] (X.ET p i)) (x : X.HD i) :
    pp.matrix d b *ᵥ (algebraMap _ _ ∘ d.equivFun x) =
      (b.baseChange _).equivFun (pp p X i x) := by
  rw [matrix_mulVec, ← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]

end

variable [Fintype I] [DecidableEq I]

/-- Absolute p-adic period matrix, étale coordinates to de Rham coordinates.
The families of vectors needn't be bundled bases for the definition. -/
def period (d : I → X.HD i) (b : I → X.ET p i) : GL I (BD p) :=
  glBetween (BD p) (fun k => 1 ⊗ₜ[ℚ_[p]] b k) (fun k => pp.full p X i (d k))

attribute [irreducible] period

variable [pp.Basic] {d : I → X.HD i} {b : I → X.ET p i}

lemma expresses_period (hd : FormsBasis (Qpbar p) d) (hb : FormsBasis ℚ_[p] b) :
    Expresses (pp.period d b).val
      (fun k => 1 ⊗ₜ[ℚ_[p]] b k) (fun k => pp.full p X i (d k)) := by
  rw [period]
  exact (hb.map_bc (IsBC.tensor ..)).expresses (hd.map_bc (pp.isBC ..))

lemma expresses_period_inv (hd : FormsBasis (Qpbar p) d) (hb : FormsBasis ℚ_[p] b) :
    Expresses ((pp.period d b)⁻¹).val
      (fun k => pp.full p X i (d k)) (fun k => 1 ⊗ₜ[ℚ_[p]] b k) :=
  (pp.expresses_period hd hb).inv
lemma period_inv_val (hd : FormsBasis (Qpbar p) d) (b : Basis I ℚ_[p] (X.ET p i)) :
    ((pp.period d b)⁻¹).val = (pp.matrix d b).map (BD.inc p) := by
  rw [map_matrix, ← Expresses.basis_iff]
  exact (pp.expresses_period_inv hd b.formsBasis).congr_right (by simp)

lemma period_inv_apply (hd : FormsBasis (Qpbar p) d) (b : Basis I ℚ_[p] (X.ET p i))
    (i' j : I) :
    (pp.period d b)⁻¹ i' j = BD.inc p (pp.matrix d b i' j) := by
  rw [pp.period_inv_val hd]
  rfl

end OAI.NumberTheory.Transcendence.Deep.PP
