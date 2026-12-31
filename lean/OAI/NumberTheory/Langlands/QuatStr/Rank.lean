module

public import OAI.NumberTheory.Langlands.QuaternionicBasic
import Mathlib.Tactic.Module

/-!
# Rank-one formula for quaternionic projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.QuatStr

open InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Q : QuatStr E)

lemma conjAct_rankOne (q : Q4) (y x : E) :
    Q.conjAct q (rankOne ℝ y x) = rankOne ℝ (Q.act q y) (Q.act q x) := by
  ext z
  obtain ⟨w, rfl⟩ := (Q.act q).surjective z
  rw [conjAct_act, rankOne_apply, rankOne_apply, LinearIsometryEquiv.inner_map_map, map_smul]

lemma proj_conjAct (q : Q4) (T : E →L[ℝ] E) :
    Q.proj (Q.conjAct q T) = Q.proj T := by
  rw [proj_apply, proj_apply]
  congr 1
  refine Fintype.sum_equiv ((Q4.mul_involutive q).toPerm _) _ _ (fun r => ?_)
  have hc : r.mul q = q.mul r := by cases q <;> cases r <;> rfl
  rw [conjAct_mul, hc]
  rfl

lemma proj_rankOne_act (q : Q4) (y x : E) :
    Q.proj (rankOne ℝ (Q.act q y) (Q.act q x)) = Q.proj (rankOne ℝ y x) := by
  rw [← conjAct_rankOne, proj_conjAct]

lemma proj_rankOne_I (y x : E) :
    Q.proj (rankOne ℝ y (Complex.I • x)) = -Q.proj (rankOne ℝ (Complex.I • y) x) := by
  rw [← Q.proj_rankOne_act .i, act_i, act_i, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, map_neg]

lemma proj_rankOne_J (y x : E) :
    Q.proj (rankOne ℝ (Q.J y) x) = -Q.proj (rankOne ℝ y (Q.J x)) := by
  rw [← Q.proj_rankOne_act .j, act_j, act_j, sq, map_neg, neg_apply, map_neg]

lemma proj_rankOne_sum (y x : E) :
    Q.proj (rankOne ℝ y x) =
      (4 : ℝ)⁻¹ • ∑ q, rankOne ℝ (Q.act q y) (Q.act q x) := by
  simp_rw [proj_apply, conjAct_rankOne]

lemma proj_rankOne_complex (y x z : E) :
    Q.proj (rankOne ℝ y x) z =
      (4 : ℝ)⁻¹ • (⟪x, z⟫_ℂ • y + ⟪Q.J x, z⟫_ℂ • Q.J y) := by
  have h (u v : E) :
      (rankOne ℝ v u + rankOne ℝ (Complex.I • v) (Complex.I • u)) z = ⟪u, z⟫_ℂ • v := by
    conv_rhs => rw [← Complex.re_add_im ⟪u, z⟫_ℂ, add_smul, mul_smul]
    rw [add_apply, rankOne_apply, rankOne_apply]
    change (⟪u, z⟫_ℂ).re • v + (⟪Complex.I • u, z⟫_ℂ).re • (Complex.I • v) = _
    simp [inner_smul_left]
  rw [proj_rankOne_sum, Q4.sum, add_assoc]
  simp only [act_one, act_i, act_j, act_k]
  rw [smul_apply, add_apply, h, h]

lemma proj_rankOne_complex_sub (y x z : E) :
    Q.proj (rankOne ℝ y x) z - Complex.I • Q.proj (rankOne ℝ (Complex.I • y) x) z =
      (2 : ℂ)⁻¹ • (⟪x, z⟫_ℂ • y) := by
  let a := ⟪x, z⟫_ℂ
  let b := ⟪Q.J x, z⟫_ℂ
  rw [proj_rankOne_complex, proj_rankOne_complex, J_I,
    smul_comm a Complex.I, smul_neg, smul_comm b Complex.I, smul_comm Complex.I ((4 : ℝ)⁻¹)]
  simp only [smul_add Complex.I, smul_neg Complex.I, smul_smul Complex.I Complex.I,
    Complex.I_mul_I]
  module

variable {Q} {S T S' T' : E →L[ℝ] E}

lemma Commutes.J_apply (hS : Q.Commutes S) (x : E) : Q.J (S x) = S (Q.J x) :=
  (hS .j x).symm

lemma Commutes.I_apply (hS : Q.Commutes S) (x : E) :
    S (Complex.I • x) = Complex.I • S x :=
  hS .i x

/-- Restriction to the positive `i`-eigenspace detects the real and imaginary
parts of a complexified quaternionic operator separately. -/
lemma plusI_inj (hS : Q.Commutes S) (hT : Q.Commutes T)
    (hS' : Q.Commutes S') (hT' : Q.Commutes T')
    (h : S + Complex.I • T = S' + Complex.I • T') : S = S' ∧ T = T' := by
  have h' (x : E) : S x + Complex.I • T x = S' x + Complex.I • T' x :=
    DFunLike.congr_fun h x
  have h'' (x : E) : S x + -(Complex.I • T x) = S' x + -(Complex.I • T' x) := by
    simpa only [map_add, J_I, hS.J_apply, hS'.J_apply, hT.J_apply, hT'.J_apply,
      LinearIsometryEquiv.apply_symm_apply] using congrArg Q.J (h' (Q.J.symm x))
  have he : S = S' := by
    ext x
    have ha (a b : E) : a = (2 : ℂ)⁻¹ • ((a + b) + (a + -b)) := by module
    rw [ha (S x) (Complex.I • T x), h', h'', ← ha]
  subst S'
  exact ⟨rfl, smul_right_injective _ Complex.I_ne_zero (add_left_cancel h)⟩

end OAI.NumberTheory.Langlands.QuatStr
