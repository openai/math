module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.MGL.Characters
public import OAI.NumberTheory.Langlands.DetNorm
public import OAI.NumberTheory.Langlands.Jacobian
public import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
import OAI.MeasureTheory.Langlands.MatMeasure

/-!
# Vector and matrix Haar scaling via the determinant

For local fields and adeles (more generally when continuous positive characters
are determined by scalars), the Jacobian of the vector action is the determinant norm.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix NNReal

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

/-- `uvol` describes the scaling of additive Haar measure. -/
class IsUnitVol (R : Type) [CommRing R] [TopologicalSpace R]
    [UnitVol R] : Prop where
  jacobian [MeasurableSpace R] [BorelSpace R] (μ : Measure R)
    [IsAddHaarMeasureForMapOrZero μ] (x : Rˣ) :
    HasJacobian μ μ (fun y ↦ (x : R) * y) (uvol x)

namespace MGL

variable {R : Type} [CommRing R] [TopologicalSpace R] [UnitVol R] {n : ℕ}

lemma detNorm_transpose (g : MGL n R) :
    detNorm (transpose g) = detNorm g :=
  congrArg uvol (Units.ext (Matrix.det_transpose g.val))

lemma detNorm_scalar (x : Rˣ) :
    detNorm (scalar (Fin n) x) = uvol x ^ n := by
  rw [← map_pow]
  refine congrArg uvol (Units.ext ?_)
  change (Matrix.diagonal (fun _ : Fin n ↦ (x : R))).det = _
  simp

variable [CharactersDetermined R]

omit [UnitVol R] in
lemma eq_of_scalar_real (f : MGL n R →* ℝ≥0) (χ : MGL n R →* ℝ)
    (hf : Continuous f) (hc : Continuous χ) (hp : ∀ g, 0 < χ g)
    (hs : ∀ x, (f (scalar (Fin n) x) : ℝ) = χ (scalar (Fin n) x))
    (g : MGL n R) : (f g : ℝ) = χ g := by
  let h : MGL n R →* ℝ≥0 :=
    { toFun := fun a ↦ ⟨χ a, (hp a).le⟩
      map_one' := NNReal.eq (map_one χ)
      map_mul' a b := NNReal.eq (map_mul χ a b) }
  have e := CharactersDetermined.eq_of_scalar f h hf
    (NNReal.isEmbedding_coe.continuous_iff.mpr hc) (fun x ↦ NNReal.eq (hs x)) g
  exact congrArg NNReal.toReal e

variable [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] [IsUnitVol R]

lemma jacobian_mulVec (μ : Measure (Fin n → R)) [IsAddHaarMeasure μ]
    (g : MGL n R) :
    HasJacobian μ μ (fun x ↦ g.val *ᵥ x) (detNorm g) := by
  obtain ⟨δ, hc, hj⟩ := exists_jacobian_add_action μ (fun (a : MGL n R) x ↦ a.val *ᵥ x)
    ((Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd)
    (fun _ ↦ Matrix.mulVec_add _) Matrix.one_mulVec
    (fun a b x ↦ (Matrix.mulVec_mulVec x a.val b.val).symm)
  suffices (δ g : ℝ) = detNorm g by rw [← this]; exact hj g
  refine eq_of_scalar_real δ detNorm hc continuous_detNorm detNorm_pos (fun z ↦ ?_) g
  rw [detNorm_scalar]
  apply (hj _).unique
  have e : (fun x ↦ (scalar (Fin n) z).val *ᵥ x) = fun x i ↦ (z : R) * x i :=
    funext fun x ↦ funext fun i ↦ Matrix.mulVec_diagonal (fun _ ↦ (z : R)) x i
  rw [e]
  simpa using (HasJacobian.pi (fun _ : Fin n ↦ IsUnitVol.jacobian addHaar z)).addHaar μ

lemma jacobian_vecMul (μ : Measure (Fin n → R)) [IsAddHaarMeasure μ]
    (g : MGL n R) :
    HasJacobian μ μ (fun x ↦ x ᵥ* g.val) (detNorm g) := by
  simp_rw [← Matrix.mulVec_transpose]
  rw [← detNorm_transpose]
  exact jacobian_mulVec μ (transpose g)

variable {ι : Type} [Fintype ι]

lemma jacobian_mul_right (μ : Measure (Matrix ι (Fin n) R)) [IsAddHaarMeasure μ]
    (g : MGL n R) :
    HasJacobian μ μ (· * g.val) (detNorm g ^ Fintype.card ι) := by
  have h : HasJacobian (matMeasure ι (Fin n) addHaar) (matMeasure ι (Fin n) addHaar)
      (· * g.val) (∏ _i : ι, detNorm g) :=
    HasJacobian.pi (fun _ : ι ↦ jacobian_vecMul (.pi fun _ ↦ addHaar) g)
  simpa using h.addHaar μ

lemma jacobian_mul_left (μ : Measure (Matrix (Fin n) ι R)) [IsAddHaarMeasure μ]
    (g : MGL n R) :
    HasJacobian μ μ (g.val * ·) (detNorm g ^ Fintype.card ι) := by
  let e : Matrix (Fin n) ι R ≃ᵐ Matrix ι (Fin n) R :=
    { toFun := Matrix.transpose
      invFun := Matrix.transpose
      left_inv := Matrix.transpose_transpose
      right_inv := Matrix.transpose_transpose
      measurable_toFun := continuous_id.matrix_transpose.measurable
      measurable_invFun := continuous_id.matrix_transpose.measurable }
  have he := HasJacobian.of_MP e (measurePreserving_matTranspose _ _ addHaar)
  have q := (he.symm.comp ((jacobian_mul_right _ (transpose g)).comp he)).addHaar μ
  rw [show e.symm ∘ ((· * (transpose g).val) ∘ e) = (g.val * ·) from ?_,
    detNorm_transpose, inv_one, mul_one, one_mul] at q
  · exact q
  · funext A
    change (Aᵀ * g.valᵀ)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

end MGL

end OAI.NumberTheory.Langlands
