module

public import OAI.NumberTheory.Langlands.QuaternionicBasic
public import Mathlib.Analysis.Quaternion
public import Mathlib.Algebra.QuaternionBasis

/-!
# Quaternionic action

Paper 3 §§10,23. Change of pair of imaginary units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.QuatStr

open scoped Quaternion InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Q : QuatStr E)

def basis : QuaternionAlgebra.Basis (E →L[ℝ] E) (-1:ℝ) 0 (-1) where
  i := (Q.act .i).toLinearIsometry.toContinuousLinearMap
  j := (Q.act .j).toLinearIsometry.toContinuousLinearMap
  k := (Q.act .k).toLinearIsometry.toContinuousLinearMap
  i_mul_i := by
    simp only [zero_smul,add_zero,neg_smul,one_smul]
    ext x
    change Complex.I • Complex.I • x = -x
    simp [smul_smul]
  j_mul_j := by
    simp only [neg_smul,one_smul]
    ext x; exact Q.sq x
  i_mul_j := rfl
  j_mul_i := by
    simp only [zero_smul,zero_sub]
    ext x; exact Q.J_I x

/-- Left quaternionic action. -/
def op : ℍ →ₐ[ℝ] E →L[ℝ] E :=
  Q.basis.liftHom

lemma op_apply (q : ℍ) (x) :
    Q.op q x = q.re • x + q.imI • (Complex.I • x) +
      q.imJ • Q.J x + q.imK • (Complex.I • Q.J x) := by
  change Q.basis.lift q x = _
  rw [QuaternionAlgebra.Basis.lift,Algebra.algebraMap_eq_smul_one]
  rfl

def i : ℍ := ⟨0,1,0,0⟩
def j : ℍ := ⟨0,0,1,0⟩

lemma op_i (x) : Q.op i x = Complex.I • x := by simp [op_apply,i]
lemma op_j (x) : Q.op j x = Q.J x := by simp [op_apply,j]

lemma inner_op (q : ℍ) (x y : E) :
    ⟪Q.op q x,y⟫_ℝ = ⟪x,Q.op (star q) y⟫_ℝ := by
  have a (x y : E) : ⟪Complex.I • x,y⟫_ℝ = -⟪x,Complex.I • y⟫_ℝ := by
    change (inner ℂ _ _).re = -(inner ℂ _ _).re
    simp [inner_smul_left,inner_smul_right]
  have b (x y : E) : ⟪Q.J x,y⟫_ℝ = -⟪x,Q.J y⟫_ℝ := by
    have h : ⟪Q.J x,Q.J (Q.J y)⟫_ℝ = ⟪x,Q.J y⟫_ℝ :=
      Q.actJ.inner_map_map x (Q.J y)
    rw [← h,Q.sq,inner_neg_right,neg_neg]
  simp [op_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,a,b]

lemma star_unit {q : ℍ} (h : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self]
  simp [Quaternion.normSq_eq_norm_mul_self,h]

lemma inner_unit {q : ℍ} (h : ‖q‖ = 1) (x y : E) :
    ⟪Q.op q x,Q.op q y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [inner_op, ← mul_apply_eq_comp, ← map_mul,star_unit h,map_one]
  rfl

lemma i_sq : i*i = -1 := by ext <;> simp [i]
lemma j_sq : j*j = -1 := by ext <;> simp [j]
lemma ij : i*j = -(j*i) := by ext <;> simp [i,j]

/-- Rotate the standard pair to (u,v). -/
structure Rotor (u v q : ℍ) : Prop where
  unit : ‖q‖ = 1
  first : u * q = q * i
  second : v * q = q * j

variable {u v : ℍ}

private lemma first (hu : u*u = -1) : ∃ a : ℍ, a ≠ 0 ∧ u*a = a*i := by
  by_cases h : u+i = 0
  · refine ⟨j,fun e => by simpa [e] using j_sq,?_⟩
    rw [eq_neg_of_add_eq_zero_left h,neg_mul,ij,neg_neg]
  · exact ⟨_,h, by rw [mul_add,add_mul,hu,i_sq,add_comm]⟩

private lemma both (hu : u*u = -1) (hv : v*v = -1) (huv : u*v = -(v*u)) :
    ∃ a : ℍ, a ≠ 0 ∧ u*a = a*i ∧ v*a = a*j := by
  obtain ⟨a,ha,e⟩ := first hu
  by_cases h : v*a + a*j = 0
  · refine ⟨a*i,mul_ne_zero ha (fun e => by simpa [e] using i_sq),
      by rw [← mul_assoc,e],?_⟩
    rw [← mul_assoc,eq_neg_of_add_eq_zero_left h,
      neg_mul,mul_assoc,mul_assoc,ij,mul_neg]
  · -- v*a+a*j anticommutes with i; right multiply j.
    let b := v*a+a*j
    have ub : u*b = -(b*i) := by
      unfold b
      rw [mul_add, ← mul_assoc u v, huv, neg_mul,mul_assoc v u,
        ← mul_assoc u a,e,add_mul]
      simp [mul_assoc,ij,add_comm]
    have vb : v*b = b*j := by
      unfold b
      rw [mul_add,← mul_assoc v v,hv,add_mul]
      simp [mul_assoc,j_sq,add_comm]
    exact ⟨b*j,mul_ne_zero h (fun e => by simpa [e] using j_sq),
      by rw [← mul_assoc,ub,neg_mul,mul_assoc,mul_assoc,ij,mul_neg,neg_neg],
      by rw [← mul_assoc,vb]⟩

lemma rotor_exists (hu : u*u = -1) (hv : v*v = -1) (huv : u*v = -(v*u)) :
    ∃ q, Rotor u v q := by
  obtain ⟨a,h,u1,u2⟩ := both hu hv huv
  exact ⟨‖a‖⁻¹ • a,by simp [norm_smul,h],
    by rw [mul_smul_comm,u1,smul_mul_assoc],
    by rw [mul_smul_comm,u2,smul_mul_assoc]⟩

private lemma central {p : ℍ} (hi : i*p = p*i) (hj : j*p = p*j) (hp : ‖p‖ = 1) :
    p = 1 ∨ p = -1 := by
  have a : p.imI = 0 := by
    have := congrArg (fun z : ℍ => z.imK) hj
    simp [j] at this
    linarith
  have b : p.imJ = 0 := by
    have := congrArg (fun z : ℍ => z.imK) hi
    simp [i] at this
    linarith
  have c : p.imK = 0 := by
    have := congrArg (fun z : ℍ => z.imJ) hi
    simp [i] at this
    linarith
  have h := Quaternion.normSq_eq_norm_mul_self p
  simp [Quaternion.normSq_def',hp,a,b,c] at h
  rcases h with h|h
  · left; ext <;> simp [h,a,b,c]
  · right; ext <;> simp [h,a,b,c]

lemma Rotor.ne {q} (h : Rotor u v q) : q ≠ 0 :=
  fun e => by simpa [e] using h.unit

lemma Rotor.unique {p q} (h : Rotor u v p) (g : Rotor u v q) :
    p = q ∨ p = -q := by
  have s : q⁻¹*p = 1 ∨ q⁻¹*p = -1 := by
    apply central _ _ (by simp [norm_mul,h.unit,g.unit])
    · apply mul_left_cancel₀ g.ne
      rw [← mul_assoc,← g.first,mul_assoc,mul_inv_cancel_left₀ g.ne,h.first,
        ← mul_assoc q,mul_inv_cancel_left₀ g.ne]
    · apply mul_left_cancel₀ g.ne
      rw [← mul_assoc,← g.second,mul_assoc,mul_inv_cancel_left₀ g.ne,h.second,
        ← mul_assoc q,mul_inv_cancel_left₀ g.ne]
  rw [← mul_inv_cancel_left₀ g.ne p]; cases s <;> simp_all

end OAI.NumberTheory.Langlands.QuatStr
