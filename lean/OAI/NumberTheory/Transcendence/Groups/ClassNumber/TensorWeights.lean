module

public import OAI.NumberTheory.Transcendence.Groups.ClassNumber.InvariantProjection
public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis

/-!
# Weights and differentials of tensor representations

Coordinate weights describe diagonal matrix actions on tensor expressions.
They also describe the derivative of the orbit map on diagonal generators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.ClassNumber

open Matrix ZTangent

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev Weight (n : Type) := (n → ℤ) →+ ℤ

def coordinateWeight (i : n) : Weight n := ⟨⟨(· i), rfl⟩, fun _ _ => rfl⟩

def weight (e : TensorExpr) : e.idx n → Weight n :=
  TensorExpr.rec (motive := fun e => e.idx n → Weight n)
    coordinateWeight 0 (fun _ _ u v => Sum.elim u v)
    (fun _ _ u v i => u i.1 + v i.2) (fun _ u => -u) e

lemma eval_weightDiag (d : n → ℤ) (z : ℂˣ) (e : TensorExpr) :
    e.eval (weightDiag d z) = weightDiag (fun i => weight e i d) z := by
  induction e with
  | x => rfl
  | one =>
    change (1 : GL Unit ℂ) = weightDiag (fun _ => 0) z
    ext; simp [weightDiag_val]
  | plus a b ha hb =>
    rw [TensorExpr.eval_plus, ha, hb]
    change _ = weightDiag (fun i => Sum.elim (weight a) (weight b) i d) z
    ext (i|i) (j|j) <;> simp [glSum_val, weightDiag_val, diagonal_apply]
  | tens a b ha hb =>
    rw [TensorExpr.eval_tens, ha, hb]
    apply Units.ext
    rw [glTens_val, weightDiag_val, weightDiag_val, weightDiag_val,
      diagonal_kronecker_diagonal]
    apply congrArg diagonal
    funext i
    exact congrArg Units.val (_root_.zpow_add z (weight a i.1 d) (weight b i.2 d)).symm
  | dual a ha =>
    rw [TensorExpr.eval_dual, ha]
    apply Units.ext
    rw [glDual_val, ← map_inv, weightDiag_val, diagonal_transpose, weightDiag_val]
    apply congrArg diagonal
    funext i
    change _ = (z ^ (-(weight a i d))).val
    rw [_root_.inv_zpow, _root_.zpow_neg]

lemma regular_weightDiag (d : n → ℤ) : Regular (weightDiag d (R := ℂ)) := by
  rw [regular_units_hom_iff]
  simp_rw [weightDiag_val]
  exact (regular_pi_iff.mpr (fun i => (regular_id'.zpow _).units_val)).matrix_diagonal

def diagonalGenerator (d : n → ℤ) : Matrix n n ℂ := diagonal (fun i => (d i : ℂ))

lemma cocharDeriv_weightDiag (d : n → ℤ) :
    cocharDeriv (weightDiag d) = diagonalGenerator d := by
  -- As in Root.Diagonal (diag_integral)
  refine ext_of_mulVec_single fun i => ?_
  rw [cocharDeriv_mulVec_of_char _ (regular_weightDiag d) _ (d i)]
  · ext; simp [diagonalGenerator, mulVec_single, Pi.single_apply]
  · intro z
    ext; simp [weightDiag_val, mulVec_single, Pi.single_apply]

variable (e : TensorExpr)

def tensorDifferential : Matrix n n ℂ →ₗ[ℂ] Matrix (e.idx n) (e.idx n) ℂ :=
  (glEquiv 1).toLinearMap ∘ₗ e.regular_eval.dmapTo (map_one _) ∘ₗ
    (glEquiv 1).symm.toLinearMap

lemma tensorDifferential_eq_deriv (D : ZTangent (1 : GL n ℂ)) :
    tensorDifferential e (glEquiv 1 D) = D.deriv (fun g => (e.eval g).val) := by
  simp only [tensorDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, glEquiv_dmapTo]

lemma tensorDifferential_diagonalGenerator (d : n → ℤ) : tensorDifferential e (diagonalGenerator d) = diagonalGenerator (fun i => weight e i d) := by
  have eq : glEquiv 1 ((regular_weightDiag d).dmapTo (map_one _) unitsDir) = diagonalGenerator d :=
    (glEquiv_dmapTo ..).trans (cocharDeriv_weightDiag d)
  rw [← eq, tensorDifferential_eq_deriv, dmapTo_deriv _ _ _ e.regular_eval.units_val.vMatrix]
  simp_rw [eval_weightDiag]
  exact cocharDeriv_weightDiag _

lemma tensorDifferential_twist (σ : GalC) (X : Matrix n n ℂ) :
    tensorDifferential e (twist σ X) = twist σ (tensorDifferential e X) := by
  obtain ⟨D,rfl⟩ := (glEquiv 1).surjective X
  have eq : glEquiv 1 ((sigmaRegular_twist σ).dmapTo (twist_one σ) D) =
      twist σ (glEquiv 1 D) :=
    (sigmaRegular_twist σ).deriv_matrix _ D regular_units_val regular_units_val (fun _ => rfl)
  rw [← eq, tensorDifferential_eq_deriv, tensorDifferential_eq_deriv]
  exact (sigmaRegular_twist σ).deriv_matrix _ D
    e.regular_eval.units_val e.regular_eval.units_val fun g => by rw [← e.twist_eval]; rfl

def adjointRepresentation : Representation ℂ (GL n ℂ) (Matrix n n ℂ) :=
  (ambientAd ⊤).comp ((MonoidHom.id _).codRestrict ⊤ (fun _ => trivial))

lemma adjointRepresentation_apply (g : GL n ℂ) (X) : adjointRepresentation g X = g.val * X * (g⁻¹).val := rfl

lemma adjointRepresentation_twist (σ : GalC) (g : GL n ℂ) (X) :
    twist σ (adjointRepresentation g X) = adjointRepresentation (twist σ g) (twist σ X) := by
  rw [adjointRepresentation_apply, adjointRepresentation_apply, twist_mul, twist_mul, ← twist_inv]; rfl

lemma tensorDifferential_conj (g : GL n ℂ) (X) :
    tensorDifferential e (adjointRepresentation g X) = adjointRepresentation (e.eval g) (tensorDifferential e X) := by
  obtain ⟨D,rfl⟩ := (glEquiv 1).surjective X
  rw [adjointRepresentation_apply, ← glEquiv_tangentAd, tensorDifferential_eq_deriv, tensorDifferential_eq_deriv,
    adjointRepresentation_apply, ← map_inv]
  exact deriv_tangentAd (ρ := (Units.coeHom _).comp e.eval)
    e.regular_eval.units_val.vMatrix g D

lemma adjointRepresentation_weightDiag (d : n → ℤ) (z : ℂˣ) (X) (a b) :
    adjointRepresentation (weightDiag d z) X a b = (z : ℂ) ^ (d a - d b) * X a b := by
  rw [adjointRepresentation_apply, ← map_inv, weightDiag_val, weightDiag_val, mul_diagonal, diagonal_mul,
    sub_eq_add_neg, zpow_add₀ z.ne_zero, _root_.zpow_neg, _root_.inv_zpow]
  simp; ring

abbrev tensorRepresentation : Representation ℂ (GL n ℂ) (e.idx n → ℂ) :=
  toRep e.eval

lemma tensorRepresentation_weightDiag (d : n → ℤ) (z : ℂˣ) (v) (i) :
    tensorRepresentation e (weightDiag d z) v i = (z : ℂ) ^ weight e i d * v i := by
  rw [tensorRepresentation, toRep_apply, eval_weightDiag, weightDiag_val, mulVec_diagonal]
  simp

def orbitDifferential (v : e.idx n → ℂ) : Matrix n n ℂ →ₗ[ℂ] (e.idx n → ℂ) where
  toFun X := tensorDifferential e X *ᵥ v
  map_add' _ _ := by rw [map_add, add_mulVec]
  map_smul' _ _ := by rw [map_smul, smul_mulVec]; rfl

lemma orbitDifferential_equivariant (g : GL n ℂ) (v X) :
    orbitDifferential e (tensorRepresentation e g v) (adjointRepresentation g X) = tensorRepresentation e g (orbitDifferential e v X) := by
  change tensorDifferential e (adjointRepresentation g X) *ᵥ ((e.eval g).val *ᵥ v) = _
  rw [tensorDifferential_conj, adjointRepresentation_apply, mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec]
  rfl

lemma orbitDifferential_twist (σ : GalC) (v) (X : Matrix n n ℂ) :
    twist σ (orbitDifferential e v X) = orbitDifferential e (twist σ v) (twist σ X) := by
  change twist σ (tensorDifferential e X *ᵥ v) = _
  rw [twist_matrix_mulVec, ← tensorDifferential_twist]; rfl

lemma orbitDifferential_diagonalGenerator (d : n → ℤ) (v i) :
    orbitDifferential e v (diagonalGenerator d) i = (weight e i d : ℂ) * v i := by
  change (tensorDifferential e (diagonalGenerator d) *ᵥ v) i = _
  rw [tensorDifferential_diagonalGenerator, diagonalGenerator, mulVec_diagonal]

end OAI.NumberTheory.Transcendence.Groups.ClassNumber
