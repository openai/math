module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Quaternionic structure and projection

A quaternionic structure `Q` on a complex inner product space is specified by
the antiunitary `Q.J` squaring to minus one (left multiplication by j; complex
scalar multiplication supplies i). We construct:

* the four unit actions `Q.act` (as real isometries),
* the symplectic form `Q.omega`,
* the projection `Q.proj` of real operators onto quaternionic operators.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace OAI.NumberTheory.Langlands

/-- A quaternionic structure on a complex inner product space. -/
structure QuatStr (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  J : E ≃ₗᵢ⋆[ℂ] E
  sq : ∀ x, J (J x) = -x

attribute [simp] QuatStr.sq

/-- The four quaternion units (representatives modulo sign). -/
inductive Q4
  | one | i | j | k
deriving DecidableEq

namespace Q4

instance : Fintype Q4 where
  elems := {one, i, j, k}
  complete q := by cases q <;> simp

lemma card : Fintype.card Q4 = 4 := by decide

lemma sum {A : Type*} [AddCommMonoid A] (f : Q4 → A) :
    ∑ q, f q = f one + f i + f j + f k := by
  rw [show Finset.univ = {one, i, j, k} from rfl]
  simp [add_assoc]

/-- Product modulo sign. -/
def mul : Q4 → Q4 → Q4
  | one, r => r
  | q, one => q
  | i, j | j, i => k
  | j, k | k, j => i
  | k, i | i, k => j
  | i, i | j, j | k, k => one

lemma mul_involutive (q : Q4) : Function.Involutive (mul q) := by
  intro r
  cases q <;> cases r <;> rfl

end Q4

namespace QuatStr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Q : QuatStr E)

@[simp]
lemma J_symm_apply (x : E) : Q.J.symm x = -Q.J x := by
  apply Q.J.injective
  simp

@[simp]
lemma J_I (x : E) : Q.J (Complex.I • x) = -(Complex.I • Q.J x) := by
  rw [map_smulₛₗ, Complex.conj_I, neg_smul]

/-- Real isometry: left multiplication by i. -/
def actI : E ≃ₗᵢ[ℝ] E where
  toFun x := Complex.I • x
  invFun x := -(Complex.I • x)
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' := smul_add _
  map_smul' c x := smul_comm _ c x
  norm_map' x := by simp [norm_smul]

/-- Real isometry: left multiplication by j. -/
def actJ : E ≃ₗᵢ[ℝ] E where
  toEquiv := Q.J.toEquiv
  map_add' := map_add Q.J
  map_smul' c x := by
    change Q.J ((c : ℂ) • x) = (c : ℂ) • Q.J x
    rw [map_smulₛₗ, Complex.conj_ofReal]
  norm_map' := Q.J.norm_map

/-- Real isometry given by one of the four units. -/
def act : Q4 → E ≃ₗᵢ[ℝ] E
  | .one => .refl ℝ E
  | .i => actI
  | .j => Q.actJ
  | .k => Q.actJ.trans actI

lemma act_one (x : E) : Q.act .one x = x := rfl
lemma act_i (x : E) : Q.act .i x = Complex.I • x := rfl
lemma act_j (x : E) : Q.act .j x = Q.J x := rfl
lemma act_k (x : E) : Q.act .k x = Complex.I • Q.J x := rfl

lemma act_mul (q r : Q4) :
    (∀ x, Q.act q (Q.act r x) = Q.act (q.mul r) x) ∨
    (∀ x, Q.act q (Q.act r x) = -Q.act (q.mul r) x) := by
  cases q <;> cases r <;> simp [Q4.mul, act_one, act_i, act_j, act_k, smul_smul]

attribute [local instance] InnerProductSpace.complexToReal

/-- The complex bilinear symplectic form. -/
def omega : E →L[ℂ] E →L[ℂ] ℂ :=
  (innerSL ℂ).comp Q.J.toContinuousLinearEquiv.toContinuousLinearMap

lemma omega_apply (x y : E) : Q.omega x y = ⟪Q.J x, y⟫_ℂ := rfl

lemma inner_J (x y : E) : ⟪Q.J x, Q.J y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  have hr (v : E) : (⟪Q.J x, Q.J v⟫_ℂ).re = (⟪x, v⟫_ℂ).re :=
    Q.actJ.inner_map_map x v
  refine Complex.ext (hr y) ?_
  rw [Complex.conj_im]
  simpa [inner_smul_right] using hr (Complex.I • y)

lemma omega_swap (x y : E) : Q.omega x y = -Q.omega y x := by
  rw [omega_apply, omega_apply, ← inner_conj_symm (Q.J y) x]
  rw [← Q.inner_J, Q.sq, inner_neg_right, neg_neg]

@[simp]
lemma omega_self (x : E) : Q.omega x x = 0 := by
  have h : 2 * Q.omega x x = 0 := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact Q.omega_swap x x
  simpa using h

@[simp]
lemma omega_J (x y : E) : Q.omega (Q.J x) (Q.J y) = conj (Q.omega x y) :=
  Q.inner_J _ _

/-- Commuting with the quaternion action. -/
def Commutes (T : E →L[ℝ] E) : Prop :=
  ∀ q x, T (Q.act q x) = Q.act q (T x)

lemma commutes_iff (T : E →L[ℝ] E) :
    Q.Commutes T ↔ (∀ x, T (Complex.I • x) = Complex.I • T x) ∧
      (∀ x, T (Q.J x) = Q.J (T x)) := by
  constructor
  · exact fun h => ⟨h .i, h .j⟩
  · rintro ⟨hi, hj⟩ q x
    cases q <;> simp [act_one, act_i, act_j, act_k, hi, hj]

/-- Conjugation by a unit action. -/
def conjAct (q : Q4) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  let e := (Q.act q).toContinuousLinearEquiv
  (e.arrowCongr e).toContinuousLinearMap

lemma conjAct_apply (q : Q4) (T : E →L[ℝ] E) (x : E) :
    Q.conjAct q T x = Q.act q (T ((Q.act q).symm x)) := rfl

lemma conjAct_act (q : Q4) (T : E →L[ℝ] E) (x : E) :
    Q.conjAct q T (Q.act q x) = Q.act q (T x) := by
  rw [conjAct_apply, LinearIsometryEquiv.symm_apply_apply]

lemma conjAct_mul (q r : Q4) (T : E →L[ℝ] E) :
    Q.conjAct q (Q.conjAct r T) = Q.conjAct (q.mul r) T := by
  ext x
  obtain ⟨y, rfl⟩ := (Q.act q).surjective x
  obtain ⟨z, rfl⟩ := (Q.act r).surjective y
  rw [conjAct_act, conjAct_act]
  rcases Q.act_mul q r with h | h
  · rw [h, h, conjAct_act]
  · rw [h, h, map_neg, conjAct_act]

lemma commutes_iff_conjAct (T : E →L[ℝ] E) :
    Q.Commutes T ↔ ∀ q, Q.conjAct q T = T := by
  constructor
  · intro h q
    ext x
    obtain ⟨y, rfl⟩ := (Q.act q).surjective x
    rw [conjAct_act, h]
  · exact fun h q x => by simpa only [h] using Q.conjAct_act q T x

/-- Projection of real operators onto quaternionic operators. -/
def proj : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (4 : ℝ)⁻¹ • ∑ q, Q.conjAct q

lemma proj_apply (T : E →L[ℝ] E) :
    Q.proj T = (4 : ℝ)⁻¹ • ∑ q, Q.conjAct q T := by
  rw [proj, smul_apply, sum_apply]

lemma commutes_proj (T : E →L[ℝ] E) : Q.Commutes (Q.proj T) := by
  rw [commutes_iff_conjAct, proj_apply]
  intro q
  simp_rw [map_smul, map_sum, conjAct_mul]
  exact congrArg _ (Equiv.sum_comp ((Q4.mul_involutive q).toPerm _) (fun r => Q.conjAct r T))

lemma proj_eq {T : E →L[ℝ] E} (h : Q.Commutes T) : Q.proj T = T := by
  simp_rw [proj_apply, (Q.commutes_iff_conjAct T).mp h]
  rw [Finset.sum_const, Finset.card_univ, Q4.card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

@[simp]
lemma proj_proj (T : E →L[ℝ] E) : Q.proj (Q.proj T) = Q.proj T :=
  Q.proj_eq (Q.commutes_proj T)

lemma norm_conjAct_le (q : Q4) (T : E →L[ℝ] E) : ‖Q.conjAct q T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [conjAct_apply, LinearIsometryEquiv.norm_map]
  simpa using T.le_opNorm ((Q.act q).symm x)

lemma norm_proj_le (T : E →L[ℝ] E) : ‖Q.proj T‖ ≤ ‖T‖ := by
  have h : (0 : ℝ) < 4 := by norm_num
  rw [proj_apply, norm_smul, norm_inv, Real.norm_ofNat, inv_mul_le_iff₀ h]
  simpa [Q4.card] using norm_sum_le_of_le Finset.univ (fun q _ => Q.norm_conjAct_le q T)

end QuatStr

end OAI.NumberTheory.Langlands
