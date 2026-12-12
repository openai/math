module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Extensions of the unit

For comparison systems, extensions of the unit by V in adapted frames
(standard coordinate injection and projection on both sides).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n : Type}

section Affine
variable [DecidableEq n] [Fintype n]
/-- Affine-linear matrix as square matrix one size larger. -/
def affMat (a : Matrix n n ℂ) (u : n → ℂ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  fromBlocks a (replicateCol _ u) 0 1

omit [DecidableEq n] in
lemma affMat_mul (a b : Matrix n n ℂ) (u v : n → ℂ) :
    affMat a u * affMat b v = affMat (a * b) (a *ᵥ v + u) := by
  simp only [affMat, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_one]
  rfl

omit [Fintype n] in
lemma affMat_one : affMat (1 : Matrix n n ℂ) 0 = 1 := fromBlocks_one

/-- Affine-linear matrix. -/
def glAffine (a : GL n ℂ) (u : n → ℂ) : GL (n ⊕ Unit) ℂ where
  val := affMat a.val u
  inv := affMat (a⁻¹).val (- ((a⁻¹).val *ᵥ u))
  val_inv := by
    rw [affMat_mul, mulVec_neg, mulVec_mulVec, Units.mul_inv, one_mulVec, neg_add_cancel,
      affMat_one]
  inv_val := by rw [affMat_mul, Units.inv_mul, add_neg_cancel, affMat_one]

lemma glAffine_val (a : GL n ℂ) (u : n → ℂ) : (glAffine a u).val = affMat a.val u := rfl

lemma glAffine_mul (a b : GL n ℂ) (u v : n → ℂ) :
    glAffine a u * glAffine b v = glAffine (a * b) (a.val *ᵥ v + u) :=
  Units.ext (affMat_mul _ _ _ _)

@[simp] lemma glAffine_one : glAffine (1 : GL n ℂ) 0 = 1 := Units.ext affMat_one

lemma glAffine_inv (a : GL n ℂ) (u : n → ℂ) :
    (glAffine a u)⁻¹ = glAffine a⁻¹ (- ((a⁻¹).val *ᵥ u)) :=
  Units.ext rfl

lemma glAffine_zero (a : GL n ℂ) : glAffine a 0 = glSum (a, 1) := Units.ext rfl

@[simp]
lemma glAffine_inj {a b : GL n ℂ} {u v : n → ℂ} :
    glAffine a u = glAffine b v ↔ a = b ∧ u = v := by
  refine ⟨fun h => ⟨Units.ext ?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · exact congrArg (fun z => z.val.toBlocks₁₁) h
  · exact congrArg (fun z i => z.val (.inl i) (.inr ())) h

/-- Translation by vector v. -/
def glTranslation (u : n → ℂ) : GL (n ⊕ Unit) ℂ := glAffine 1 u

lemma glTranslation_mul (u v : n → ℂ) :
    glTranslation u * glTranslation v = glTranslation (u + v) := by
  rw [glTranslation, glTranslation, glAffine_mul, one_mul, Units.val_one, one_mulVec, add_comm]
  rfl

@[simp] lemma glTranslation_zero : glTranslation (0 : n → ℂ) = 1 := glAffine_one

lemma glTranslation_inverse (u : n → ℂ) :
    (glTranslation u)⁻¹ = glTranslation (-u) := by
  simp [glTranslation, glAffine_inv]

lemma glAffine_mul_glTranslation (a : GL n ℂ) (u v : n → ℂ) :
    glAffine a u * glTranslation v = glAffine a (a.val *ᵥ v + u) := by
  rw [glTranslation, glAffine_mul, mul_one]

lemma glTranslation_mul_glAffine (u : n → ℂ) (a : GL n ℂ) (v : n → ℂ) :
    glTranslation u * glAffine a v = glAffine a (v + u) := by
  rw [glTranslation, glAffine_mul, Units.val_one, one_mulVec, one_mul]

lemma glTranslation_conj (a : GL n ℂ) (u v : n → ℂ) :
    glAffine a u * glTranslation v * (glAffine a u)⁻¹ = glTranslation (a.val *ᵥ v) := by
  rw [mul_inv_eq_iff_eq_mul, glAffine_mul_glTranslation, glTranslation_mul_glAffine,
    add_comm _ u]

end Affine

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*} [DecidableEq n] [Fintype n]
variable (V : RSys K I n) (u : n → ℂ) (t : I → n → ℂ)

/-- Extension of the unit, in adapted frames. The vector u records
the difference de Rham lift minus Betti lift (in Betti coordinates).
Each slot has an additional translation t. -/
@[simps]
def affineExtension : RSys K I (n ⊕ Unit) where
  P := glAffine V.P (-(V.P.val *ᵥ u))
  T i := glAffine (V.T i) (t i)

lemma affineExtension_P_inv : (V.affineExtension u t).P⁻¹ = glAffine V.P⁻¹ u := by
  rw [affineExtension_P, glAffine_inv, mulVec_neg, mulVec_mulVec, Units.inv_mul, one_mulVec,
    neg_neg]

lemma affineExtension_P_eq : (V.affineExtension u t).P = (glAffine V.P⁻¹ u)⁻¹ :=
  by rw [← V.affineExtension_P_inv u t, inv_inv]

/-- Variant where each slot preserves the canonical de Rham lift. -/
def centeredExtension : RSys K I (n ⊕ Unit) :=
  V.affineExtension u (fun i => u - ((V.T i).val *ᵥ u))

lemma centeredExtension_P_inv : (V.centeredExtension u).P⁻¹ = glAffine V.P⁻¹ u :=
  affineExtension_P_inv ..

lemma centeredExtension_T (i : I) :
    (V.centeredExtension u).T i = glAffine (V.T i) (u - ((V.T i).val *ᵥ u)) :=
  rfl

end RSys
end OAI.NumberTheory.Transcendence.Groups
