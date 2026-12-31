module

public import OAI.NumberTheory.Langlands.QuatStr.Rotor
public import OAI.NumberTheory.Langlands.QuatStr.Sigma

/-!
# Gaussian coordinates for rotated pairs

Paper 3 §23. For a rotor q carrying i,j to u,v, work in V=E
via `gauss q`; the σ map is independent of rotor in this model.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.QuatStr

open Analysis.Langlands LinearAlgebra.Langlands

open scoped Quaternion InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Q : QuatStr E)

local notation "C" => Complexif E
local notation "r" => (Real.sqrt 2)⁻¹

/-- Gaussian coordinates. -/
def gauss (q : ℍ) : E →L[ℂ] C :=
  Complexif.ofRe (r • Q.op q)

lemma gauss_re (q x) : (Q.gauss q x).re = r • Q.op q x :=
  Complexif.ofRe_re (r • Q.op q) x
lemma gauss_im (q x) : (Q.gauss q x).im = -(r • Q.op q (Complex.I • x)) :=
  Complexif.ofRe_im (r • Q.op q) x

abbrev run (q : ℍ) : C →L[ℂ] C := Complexif.mapL (Q.op q)
lemma run_re (q z) : (Q.run q z).re = Q.op q z.re := rfl
lemma run_im (q z) : (Q.run q z).im = Q.op q z.im := rfl

lemma run_gauss (p q x) : Q.run p (Q.gauss q x) = Q.gauss (p*q) x := by
  ext
  · rw [run_re,gauss_re,gauss_re,map_smul,map_mul]; rfl
  · rw [run_im,gauss_im,gauss_im,map_neg,map_smul,map_mul]; rfl

variable {u v q : ℍ}

lemma gauss_pos (h : Rotor u v q) (x) :
    Q.run u (Q.gauss q x) = Complex.I • Q.gauss q x := by
  rw [run_gauss,h.first,← map_smul]
  ext
  · rw [gauss_re,gauss_re,map_mul,mul_apply_eq_comp,op_i]
  · rw [gauss_im,gauss_im,map_mul,mul_apply_eq_comp,op_i]

lemma gauss_back (h : Rotor u v q) {z}
    (hz : Q.run u z = Complex.I • z) :
    Q.gauss q (Real.sqrt 2 • Q.op q⁻¹ z.re) = z := by
  have a := Q.gauss_pos h (Real.sqrt 2 • Q.op q⁻¹ z.re)
  have e : (Q.gauss q (Real.sqrt 2 • Q.op q⁻¹ z.re)).re = z.re := by
    rw [gauss_re,map_smul,inv_smul_smul₀ (by positivity),
      ← mul_apply_eq_comp,← map_mul,mul_inv_cancel₀ h.ne,map_one]; rfl
  ext
  · exact e
  · have b := congrArg Complexif.re a
    rw [run_re,e,← run_re,hz] at b
    simpa using b.symm

lemma gauss_run (h : Rotor u v q) (x) :
    Q.run v (Q.gauss q x) = Complexif.conj (Q.gauss q (Q.J x)) := by
  rw [run_gauss,h.second]
  ext
  · rw [Complexif.conj_re,gauss_re,gauss_re,map_mul,mul_apply_eq_comp,op_j]
  · rw [Complexif.conj_im,gauss_im,gauss_im,map_mul,mul_apply_eq_comp,op_j,J_I]
    simp

/-- Complex bilinear extension of g. -/
def metric (z w : C) : ℂ :=
  ⟨⟪z.re,w.re⟫_ℝ - ⟪z.im,w.im⟫_ℝ, ⟪z.re,w.im⟫_ℝ + ⟪z.im,w.re⟫_ℝ⟩

private lemma rr : r*r = 2⁻¹ := by
  rw [← pow_two,inv_pow,Real.sq_sqrt]; norm_num

lemma gauss_inner (h : Rotor u v q) (x y) :
    metric (Complexif.conj (Q.gauss q x)) (Q.gauss q y) = ⟪x,y⟫_ℂ := by
  have e (x y : E) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := rfl
  simp only [metric,Complexif.conj_re,Complexif.conj_im,gauss_re,gauss_im,neg_neg,
    inner_neg_right,real_inner_smul_left,real_inner_smul_right,Q.inner_unit h.unit,
    ← mul_assoc,rr]
  apply Complex.ext <;> simp [e,inner_smul_left,inner_smul_right] <;> ring

lemma gauss_omega (h : Rotor u v q) (x y) :
    metric (Q.run v (Q.gauss q x)) (Q.gauss q y) = Q.omega x y := by
  rw [gauss_run Q h,gauss_inner Q h,omega_apply]

/-- Symmetric product, complexified. -/
def pair (z w : C) : Complexif (PSquare ℝ E) :=
  ⟨PSquare.mul ℝ z.re w.re - PSquare.mul ℝ z.im w.im,
    PSquare.mul ℝ z.re w.im + PSquare.mul ℝ z.im w.re⟩

private lemma pair_add (x y z : C) : pair (x+y) z = pair x z + pair y z := by
  ext <;> simp [pair] <;> abel
private lemma pair_smul (c : ℂ) (x y : C) : pair (c • x) y = c • pair x y := by
  ext <;> simp [pair] <;> module
private lemma pair_comm (x y : C) : pair x y = pair y x := by
  simp [pair,PSquare.mul_comm,add_comm]

lemma change_q (q : ℍ) (x) :
    Q.gauss q x =
      (⟨q.re,q.imI⟩ : ℂ) • Q.gauss 1 x +
      (⟨q.imJ,-q.imK⟩ : ℂ) • Q.gauss j x := by
  ext
  · simp only [gauss_re,Complexif.add_re,Complexif.smul_re,gauss_im,op_j,J_I,map_one]
    rw [op_apply]
    simp
    module
  · simp only [gauss_im,Complexif.add_im,Complexif.smul_im,gauss_re,op_j,J_I,map_one]
    rw [op_apply,J_I]
    simp [smul_smul]
    module

private def cross (s t : E → C) (x y : E) :=
  pair (t x) (s y) - pair (t y) (s x)

private lemma det (a b c d : ℂ) (s t : E → C) (x y : E) :
    cross (fun x => a • s x + b • t x) (fun x => c • s x + d • t x) x y =
      (a*d-b*c) • cross s t x y := by
  simp only [cross,pair_add,pair_smul]
  simp_rw [pair_comm _ (_+_),pair_add,pair_smul]
  simp only [pair_comm]
  module

lemma det_q {q : ℍ} (h : ‖q‖ = 1) :
    (⟨q.re,q.imI⟩ : ℂ) * ⟨(q*j).imJ,-(q*j).imK⟩ -
      ⟨q.imJ,-q.imK⟩ * ⟨(q*j).re,(q*j).imI⟩ = 1 := by
  have e := Quaternion.normSq_eq_norm_mul_self q
  rw [h,mul_one,Quaternion.normSq_def'] at e
  apply Complex.ext <;> simp [j] <;> linarith

private lemma cross_q (h : Rotor u v q) (x y) :
    cross (Q.gauss q) (fun x => Q.run v (Q.gauss q x)) x y =
      cross (Q.gauss 1) (Q.gauss j) x y := by
  have e (p : ℍ) : (Q.gauss p : E → C) = _ :=
    funext (Q.change_q p)
  simp_rw [run_gauss,h.second]
  rw [e q,e (q*j),det,det_q h.unit,one_smul]

private lemma cross_re (x y : E) :
    (cross (Q.gauss 1) (Q.gauss j) x y).re = (2:ℝ) • (Q.sigma x y).re := by
  rw [sigma_re,avg_apply,Q4.sum]
  simp only [act_one,act_i,act_j,act_k,cross,pair,gauss_re,gauss_im,op_j,map_one]
  simp [smul_smul,rr]
  simp only [PSquare.mul_comm]
  module

private lemma cross_std (x y : E) :
    cross (Q.gauss 1) (Q.gauss j) x y = (2:ℝ) • Q.sigma x y := by
  ext
  · rw [cross_re,Complexif.real_smul_re]
  · have s : cross (Q.gauss 1) (Q.gauss j) (Complex.I • x) y =
        Complex.I • cross (Q.gauss 1) (Q.gauss j) x y := by
      rw [cross,cross,map_smul,map_smul,pair_smul,pair_comm _ (_ • _),pair_smul,
        pair_comm _ (Q.gauss 1 x),smul_sub]
    have e := Q.cross_re (Complex.I • x) y
    rw [s,map_smul] at e
    rw [Complexif.real_smul_im]
    simpa using e

/-- Equation ring:sigma, with arbitrary pair of units. -/
theorem gauss_sigma (h : Rotor u v q) (x y) :
    Q.sigma x y =
      (2:ℝ)⁻¹ •
        (pair (Q.run v (Q.gauss q x)) (Q.gauss q y) -
          pair (Q.run v (Q.gauss q y)) (Q.gauss q x)) := by
  change _ = _ • cross (Q.gauss q) (fun x => Q.run v (Q.gauss q x)) x y
  rw [cross_q Q h,cross_std,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma gauss_neg (q x) : Q.gauss (-q) x = -(Q.gauss q x) := by
  ext <;> simp [gauss_re,gauss_im]

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (P : QuatStr D)
  (f : E →L[ℝ] D) (hf : ∀ x, f (Complex.I • x) = Complex.I • f x)
  (hj : ∀ x, f (Q.J x) = P.J (f x))
include hf hj

lemma op_nat (q x) : f (Q.op q x) = P.op q (f x) := by
  simp only [op_apply,map_add,map_smul,hf,hj]

lemma gauss_nat (q x) :
    Complexif.mapL f (Q.gauss q x) = P.gauss q (f x) := by
  ext
  · change f (Q.gauss q x).re = _
    rw [gauss_re,gauss_re,map_smul,Q.op_nat P f hf hj]
  · change f (Q.gauss q x).im = _
    rw [gauss_im,gauss_im,map_neg,map_smul,Q.op_nat P f hf hj,hf]

end OAI.NumberTheory.Langlands.QuatStr
