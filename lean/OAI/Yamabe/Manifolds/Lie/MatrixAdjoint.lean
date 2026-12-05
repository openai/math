module

public import OAI.Yamabe.Manifolds.Lie.Adjoint

namespace OAI

/-! Adjoint and bracket in GL or Banach algebra units. -/

noncomputable section

namespace Yamabe.Manifolds

section

open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem deriv_exp (x : A) : HasDerivAt (fun t : ℝ => exp (t • x)) x 0 := by
  simpa using hasDerivAt_exp_smul_const x (0 : ℝ)

private theorem ad_conj (l : A ≃L[ℝ] A) (g gi : A)
    (h : ∀ x, exp (l x) = g * exp x * gi) (x : A) :
    l x = g * x * gi := by
  apply (deriv_exp (l x)).unique
  simp_rw [← map_smul, h]
  exact ((deriv_exp x).const_mul _).mul_const _

private theorem ad_comm (l : A →L[ℝ] A →L[ℝ] A)
    (x y : A) (h : ∀ u, exp (l u) y = exp u * y * exp (-u)) :
    l x y = x * y - y * x := by
  have d := (deriv_exp (l x)).clm_apply (hasDerivAt_const _ y)
  rw [map_zero, add_zero] at d
  apply d.unique
  simp_rw [← map_smul, h, ← smul_neg]
  simpa [sub_eq_add_neg] using! ((deriv_exp x).mul_const y).mul (deriv_exp (-x))

end

public section

open scoped Yamabe.NormedInstances

private theorem ad_exp {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    (x y : Lie G) :
    NormedSpace.exp (Lie.ad G x) y = Lie.Ad G (Lie.exp G x) y := by
  rw [(Lie.Ad G).map_exp]
  rfl

namespace Lie

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem Ad_units (g : Aˣ) (x : A) : Ad Aˣ g x = g * x * (↑g⁻¹ : A) :=
  ad_conj _ _ _ (fun u => congrArg Units.val (exp_Ad Aˣ g u)) x

theorem ad_units (x y : A) : ad Aˣ x y = x * y - y * x :=
  ad_comm _ x y fun u => by
    rw [ad_exp, Ad_units, ← exp_neg, exp_units, exp_units]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem Ad_gl (g : E ≃L[ℝ] E) (x : E →L[ℝ] E) :
    Ad (E ≃L[ℝ] E) g x = g.toContinuousLinearMap ∘L x ∘L g.symm.toContinuousLinearMap :=
  ad_conj (Ad _ g) g g.symm (fun u =>
    congrArg ContinuousLinearEquiv.toContinuousLinearMap (exp_Ad _ g u)) x

theorem ad_gl (x y : E →L[ℝ] E) :
    ad (E ≃L[ℝ] E) x y = x ∘L y - y ∘L x :=
  ad_comm _ x y fun u => by
    rw [ad_exp, Ad_gl]
    rfl

end Lie

end

end Yamabe.Manifolds

end

end OAI
