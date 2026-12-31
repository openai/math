module

public import OAI.NumberTheory.Langlands.QuaternionicBasic
public import OAI.LinearAlgebra.Langlands.OfRe
public import OAI.Analysis.Langlands.PSquare

/-!
# From alternating complex tensors to symmetric real tensors

Paper 3 (`ring:sigma`). Here and throughout we work directly on
`V = E`, identified with the positive eigenspace in the complexification
by `x ↦ (x - i I x)/√2`, where `I` means multiplication by `i`
on `E`. In these coordinates the real part of the symmetric product
map is

    (x,y) ↦ ( (Jx)y + (IJx)(Iy) - x(Jy) - (Ix)(IJy) ) / 4,

i.e., the four-unit average of the symmetric product at `(Jx,y)`.
We use this formula as the definition (`sigma_re`, `avg_apply`).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.QuatStr

open Analysis.Langlands LinearAlgebra.Langlands

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Q : QuatStr E)

/-- Quaternionic average of the symmetric product. -/
def avg : E →L[ℝ] E →L[ℝ] PSquare ℝ E :=
  (4 : ℝ)⁻¹ • ∑ q,
    let a := (Q.act q).toLinearIsometry.toContinuousLinearMap
    (PSquare.mul ℝ).bilinearComp a a

lemma avg_apply (x y : E) :
    Q.avg x y = (4 : ℝ)⁻¹ • ∑ q, PSquare.mul ℝ (Q.act q x) (Q.act q y) := by
  simp only [avg, smul_apply, sum_apply]
  rfl

lemma avg_comm (x y : E) : Q.avg x y = Q.avg y x := by
  simp [avg_apply, PSquare.mul_comm]

lemma avg_act (r : Q4) (x y : E) : Q.avg (Q.act r x) (Q.act r y) = Q.avg x y := by
  rw [avg_apply, avg_apply]
  congr 1
  refine Fintype.sum_equiv ((Q4.mul_involutive r).toPerm _) _ _ (fun q => ?_)
  have hc : q.mul r = r.mul q := by cases q <;> cases r <;> rfl
  rcases Q.act_mul q r with h | h
  · rw [h, h, hc]
    rfl
  · rw [h, h, hc, map_neg, map_neg, neg_apply, neg_neg]
    rfl

lemma avg_I (x y : E) :
    Q.avg (Complex.I • x) y = -Q.avg x (Complex.I • y) := by
  rw [← Q.avg_act .i, act_i, act_i, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_apply]

lemma avg_J (x y : E) : Q.avg (Q.J x) y = -Q.avg x (Q.J y) := by
  rw [← Q.avg_act .j, act_j, act_j, Q.sq, map_neg, neg_apply]

lemma avg_balanced (x y : E) :
    Q.avg (Q.J (Complex.I • x)) y = Q.avg (Q.J x) (Complex.I • y) := by
  rw [J_I, map_neg, neg_apply, avg_I, neg_neg]

/-- Alternating bilinear map into the complexified symmetric square. -/
def sigma : E →L[ℂ] E →L[ℂ] Complexif (PSquare ℝ E) :=
  Complexif.bilinearOfRe
    (Q.avg.comp Q.actJ.toLinearIsometry.toContinuousLinearMap)
    Q.avg_balanced

lemma sigma_re (x y : E) : (Q.sigma x y).re = Q.avg (Q.J x) y := by
  erw [sigma, Complexif.bilinearOfRe_re]
  rfl

lemma sigma_im (x y : E) : (Q.sigma x y).im = -Q.avg (Q.J x) (Complex.I • y) := by
  erw [sigma, Complexif.bilinearOfRe_im]
  rfl

lemma sigma_swap (x y : E) : Q.sigma x y = -Q.sigma y x := by
  ext
  · rw [sigma_re, Complexif.neg_re, sigma_re, avg_J, avg_comm]
  · rw [sigma_im, Complexif.neg_im, sigma_im, avg_J, avg_comm, avg_balanced]

lemma sigma_J (x y : E) :
    Q.sigma (Q.J x) (Q.J y) = Complexif.conj (Q.sigma x y) := by
  ext
  · rw [sigma_re, Complexif.conj_re, sigma_re]
    exact Q.avg_act .j _ _
  · rw [sigma_im, Complexif.conj_im, sigma_im, neg_neg, sq, map_neg, neg_apply,
      neg_neg, avg_J, J_I, map_neg, neg_neg]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (P : QuatStr F)

lemma act_map (f : E →L[ℂ] F) (hf : ∀ x, f (Q.J x) = P.J (f x)) (q : Q4) (x : E) :
    P.act q (f x) = f (Q.act q x) := by
  cases q <;> simp [act_one, act_i, act_j, act_k, hf]

set_option backward.isDefEq.respectTransparency.types false in
lemma avg_map (f : E →L[ℂ] F) (hf : ∀ x, f (Q.J x) = P.J (f x)) (x y : E) :
    P.avg (f x) (f y) = PSquare.map (f.restrictScalars ℝ) (Q.avg x y) := by
  simp [avg_apply, Q.act_map P f hf]

lemma sigma_map (f : E →L[ℂ] F) (hf : ∀ x, f (Q.J x) = P.J (f x)) (x y : E) :
    P.sigma (f x) (f y) =
      Complexif.mapL (PSquare.map (f.restrictScalars ℝ)) (Q.sigma x y) := by
  ext
  · change _ = PSquare.map _ (Q.sigma x y).re
    rw [sigma_re, sigma_re, ← hf, Q.avg_map P f hf]
  · change _ = PSquare.map _ (Q.sigma x y).im
    rw [sigma_im, sigma_im, ← hf, ← map_smul, Q.avg_map P f hf, map_neg]

end OAI.NumberTheory.Langlands.QuatStr
