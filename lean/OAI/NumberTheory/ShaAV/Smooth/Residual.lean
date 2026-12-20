module

public import OAI.NumberTheory.ShaAV.Smooth.Dimension
public import OAI.NumberTheory.ShaAV.Smooth.SystemInf

/-!
# Differential closure of residual equations

A residual polynomial is one vanishing on shifted affine coordinates.
For each parameter direction, the square system gives a polynomial vector
field: the implicit derivative, multiplied by the square of the Jacobian
determinant. Residuals are stable under differentiation along this field.

Indeed wherever the determinant is nonzero, the parameters are regular,
so by tangent dimension we can lift the direction to a tangent vector. By
the system identity, this lift must equal the implicit derivative; it kills
residuals. Where the determinant is zero, our field vanishes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.AV

open MvPolynomial

variable {X : AV} {x y : X}

lemma Residual.dPol_eq_zero {f : MvPolynomial X.ι ℂ} (hf : X.Residual x f)
    (hy : X.coord y X.den ≠ 0) {v : X.ι → ℂ} (hv : v ∈ X.tangent y X.den) :
    dPol f (X.aff y X.den - X.aff x X.den) v = 0 := by
  obtain ⟨ξ, hξ, hd⟩ := PV.Inf.exists_dirsAff hy (fun _ : Unit => hv)
  let z i := ξ.aff X.den i - algebraMap ℂ (MultiDual Unit) (X.aff x X.den i)
  have e₁ : (fun i => (z i).fst) = X.aff y X.den - X.aff x X.den := by
    funext i
    simp [z, TrivSqZeroExt.algebraMap_eq_inl, ξ.dual_fst_aff, hξ]
  have e₂ : (fun i => (z i).snd ()) = v := by
    simp only [z, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.snd_inl, sub_zero]
    exact congrFun hd ()
  have h : aeval z f = 0 := hf.aeval_eq_zero ξ (by rwa [hξ])
  rw [← e₁, ← e₂, ← MultiDual.snd_aeval, h]
  rfl

namespace Params.System

variable {p : X.Params} (S : p.System x)

/-- Jacobian matrix. -/
def J : Matrix X.ι X.ι (MvPolynomial X.ι ℂ) :=
  Matrix.of fun i j => pderiv j (S.q i)

lemma eval_J_mulVec (z v : X.ι → ℂ) (i : X.ι) :
    ((MvPolynomial.eval z).mapMatrix S.J).mulVec v i = dPol (S.q i) z v :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma eval_zero_J : (MvPolynomial.eval 0).mapMatrix S.J = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.one_mulVec]
  funext i
  rw [S.eval_J_mulVec, S.jac]

lemma eval_zero_det : MvPolynomial.eval 0 S.J.det = 1 := by
  rw [RingHom.map_det, S.eval_zero_J, Matrix.det_one]

lemma jac_tangent (hy : X.coord y X.den ≠ 0)
    {v : X.ι → ℂ} (hv : v ∈ X.tangent y X.den) (i : X.ι) :
    ((MvPolynomial.eval (X.aff y X.den - X.aff x X.den)).mapMatrix S.J).mulVec v i =
      ∑ a, S.A i a * p.lin v a := by
  rw [S.eval_J_mulVec]
  simpa only [dPol_sub, sub_eq_zero, dPol_sum, dPol_mul, dPol_linPol,
    dPol_C, eval_C, mul_zero, add_zero] using (S.residual i).dPol_eq_zero hy hv

lemma reg_of_det (hy : X.coord y X.den ≠ 0)
    (hdet : MvPolynomial.eval (X.aff y X.den - X.aff x X.den) S.J.det ≠ 0) :
    p.Reg y := by
  refine ⟨hy, fun v hv h => ?_⟩
  have he : p.lin v = 0 := funext h
  rw [RingHom.map_det] at hdet
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [Matrix.mulVec_zero]
  funext i
  rw [S.jac_tangent hy hv, he]
  simp

lemma exists_tangentLift (hy : X.coord y X.den ≠ 0)
    (hdet : MvPolynomial.eval (X.aff y X.den - X.aff x X.den) S.J.det ≠ 0)
    (a : Fin X.g) :
    ∃ v ∈ X.tangent y X.den, p.lin v = Pi.single a 1 ∧
      ∀ i, ((MvPolynomial.eval (X.aff y X.den - X.aff x X.den)).mapMatrix S.J).mulVec v i =
        S.A i a := by
  obtain ⟨v, hv, he⟩ := (p.reg_iff_exists hy (X.tangent_dimension hy)).mp
    (S.reg_of_det hy hdet) (Pi.single a 1)
  exact ⟨v, hv, he, fun i => by
    rw [S.jac_tangent hy hv, he]
    simp [Pi.single_apply]⟩

lemma lin_A (a : Fin X.g) : p.lin (fun i => S.A i a) = Pi.single a 1 := by
  obtain ⟨v, _, he, hv⟩ := S.exists_tangentLift S.chart
    (by rw [sub_self, S.eval_zero_det]; exact one_ne_zero) a
  simp only [sub_self, S.eval_zero_J, Matrix.one_mulVec] at hv
  exact (congrArg p.lin (funext hv)).symm.trans he

/-- Differentiation along the determinant-cleared implicit vector field. -/
def D (a : Fin X.g) (f : MvPolynomial X.ι ℂ) : MvPolynomial X.ι ℂ :=
  S.J.det * ∑ j, (S.J.adjugate.mulVec fun i => C (S.A i a)) j * pderiv j f

lemma map_D {R : Type*} [CommRing R]
    (φ : MvPolynomial X.ι ℂ →+* R) (a : Fin X.g) (f : MvPolynomial X.ι ℂ)
    (v : X.ι → R) (hv : ∀ i, (φ.mapMatrix S.J).mulVec v i = φ (C (S.A i a))) :
    φ (S.D a f) = φ S.J.det ^ 2 * ∑ j, v j * φ (pderiv j f) := by
  have he (j : X.ι) :
      φ ((S.J.adjugate.mulVec fun i => C (S.A i a)) j) = φ S.J.det * v j := by
    rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      show φ ∘ (fun i => C (S.A i a)) = (φ.mapMatrix S.J).mulVec v from (funext hv).symm,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      RingHom.map_det]
    rfl
  simp only [D, map_mul, map_sum, he, mul_assoc, ← Finset.mul_sum, sq]

lemma residual_D (a : Fin X.g) {f : MvPolynomial X.ι ℂ} (hf : X.Residual x f) :
    X.Residual x (S.D a f) := by
  intro y hy
  by_cases h : MvPolynomial.eval (X.aff y X.den - X.aff x X.den) S.J.det = 0
  · rw [D, map_mul, h, zero_mul]
  · obtain ⟨v, hv, _, he⟩ := S.exists_tangentLift hy h a
    rw [S.map_D _ _ _ v (by simpa using he), ← dPol_apply,
      hf.dPol_eq_zero hy hv, mul_zero]

lemma A_injective {R : Type*} [CommRing R] (φ : ℂ →+* R) (u v : Fin X.g → R)
    (h : ∀ i, ∑ a, φ (S.A i a) * u a = ∑ a, φ (S.A i a) * v a) :
    u = v := by
  funext b
  have recover (w : Fin X.g → R) :
      ∑ i, φ (p.mat b i) * ∑ a, φ (S.A i a) * w a = w b := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have he (a : Fin X.g) : ∑ i, p.mat b i * S.A i a = if b = a then 1 else 0 :=
      (congrFun (S.lin_A a) b).trans (Pi.single_apply ..)
    simp [he, apply_ite φ]
  rw [← recover u, ← recover v]
  simp_rw [h]

end Params.System
end SAV.AV
