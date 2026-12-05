module

public import OAI.Yamabe.Surgery.Drilling.AnnulusScales
public import OAI.Yamabe.Rn.Coordinates

namespace OAI

/-! # The radial corridor coframe, pointwise
For gluing we characterize its value, a CLM, by an explicit formula.
Rather than package that formula as a CLM separately, we show certain
geometrically-defined CLMs satisfy the formula and agree on overlaps.

This file provides linear algebra and all pointwise analytic estimates,
without manifold dependencies.
-/

set_option autoImplicit false

@[expose] public noncomputable section
open Set
open Real (exp)
open scoped Real

namespace Yamabe.Surgery.Drilling.HolonomyTransfer

abbrev Vec := ℝ × (Fin 3 → ℝ)
abbrev Response := Vec →L[ℝ] E4

def concat (u : ℂ) (w : ℝ × ℝ) : E4 := E4.mk u.re u.im w.1 w.2

lemma concat_sq (u : ℂ) (w : ℝ × ℝ) : ‖concat u w‖^2 = ‖u‖^2 + sqr w := by
  rw [Rn.norm_sq_eq_sum, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  simp [concat, sqr]; ring

def ang (i : Fin 3) : Vec := (0, Pi.single i 1)

def annBasis : (Fin 4 → ℝ) ≃L[ℝ] Vec :=
  (Fin.consEquivL ℝ (fun _ : Fin 4 => ℝ)).symm

def signedJac (S : Response) : ℝ :=
  (E4.equiv.toContinuousLinearMap ∘L S ∘L annBasis.toContinuousLinearMap).toLinearMap.det

def jac (S : Response) : ℝ := |signedJac S|

private lemma block_det (A : Matrix (Fin 4) (Fin 4) ℝ)
    (a : A 0 2 = 0) (b : A 0 3 = 0) (c : A 1 2 = 0) (d : A 1 3 = 0) :
    A.det = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 2 2 * A 3 3 - A 2 3 * A 3 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [a, b, c, d, Matrix.det_fin_three, show (1 : Fin 4).succAbove 2 = 3 from rfl]
  ring

def Block (N : ℝ → ℝ → ℂ) (T : ℝ → ℝ → ℝ × ℝ) (S : Response) : Prop :=
  ∀ v, S v = concat (N v.1 (v.2 0)) (T (v.2 0 / 2 + v.2 1) (v.2 2))

variable {N : ℝ → ℝ → ℂ} {T : ℝ → ℝ → ℝ × ℝ}
  {S S' : Response}

lemma Block.unique (h : Block N T S) (h' : Block N T S') : S = S' :=
  ContinuousLinearMap.ext fun v => (h v).trans (h' v).symm

private lemma annBasis_val (x : Fin 4 → ℝ) :
    annBasis x = (x 0, fun i => x i.succ) := rfl

lemma Block.signedJac_eq (h : Block N T S) (h0 : N 0 0 = 0) :
    signedJac S = complexArea (N 1 0) (N 0 1) * areaR (T 1 0) (T 0 1) := by
  unfold Block at h
  rw [signedJac, ← LinearMap.det_toMatrix', block_det]
  all_goals simp [LinearMap.toMatrix'_apply, h, concat, annBasis_val, h0, complexArea, areaR]

lemma Block.rad_sq (h : Block N T S) (h0 : T 0 0 = (0,0)) :
    ‖S (1,0)‖^2 = ‖N 1 0‖^2 := by
  rw [h _, concat_sq]; simp [h0, sqr]

lemma ang_0 {i : Fin 3} (hi : i ≠ 0) : (ang i).2 0 = 0 := by simp [ang, Ne.symm hi]

lemma ang_axis {i : Fin 3} (hi : i ≠ 0) : Axis ((ang i).2 1) ((ang i).2 2) := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals simp [Axis, ang]

lemma Block.ang_sq (h : Block N T S) (h0 : N 0 0 = 0) {i : Fin 3} (hi : i ≠ 0) :
    ‖S (ang i)‖^2 = sqr (T ((ang i).2 1) ((ang i).2 2)) := by
  rw [h _, concat_sq, ang_0 hi, show (ang i).1 = 0 from rfl, h0]
  simp

/-- Pointwise form from a chosen unit direction of raw momentum. -/
def AlmostKahlerBlock (P : CornerProfile) (R r : ℝ) (z : ℂ) :=
  Block (normal P r z) (short P R r z)

def Distortion (R r : ℝ) (S : Response) : Prop :=
  ∀ i : Fin 3, i ≠ 0 →
    r * ‖S (1,0)‖^2 * ‖S (ang i)‖^2 ≤ exp (0.79 * R) * jac S

variable {P : CornerProfile} {δ C Cm CM R r : ℝ} {z z' : ℂ}

lemma AlmostKahlerBlock.unique (h : AlmostKahlerBlock P R r z S)
    (h' : AlmostKahlerBlock P R r z S') : S = S' :=
  Block.unique h h'

lemma AlmostKahlerBlock.change (h : AlmostKahlerBlock P R r z S) (hz : z'^2 = z^2) :
    AlmostKahlerBlock P R r z' S := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with rfl | rfl
  · exact h
  intro v; rw [normal_even, short_even]
  exact h v

lemma AlmostKahlerBlock.jac_eq (h : AlmostKahlerBlock P R r z S) (hr : 0 ≤ r) (hz : ‖z‖ = 1) :
    jac S = π * k R^2 * r := by
  rw [jac, Block.signedJac_eq h (normal_zero ..), ak_det hz,
    abs_neg, abs_of_nonneg (by positivity)]

lemma AlmostKahlerBlock.distortion (h : AlmostKahlerBlock P R r z S) (hr : 1 ≤ r) (hz : ‖z‖ = 1)
    (hl : ScaleConditions δ C Cm CM R) (hb : ProfileBound P C) : Distortion R r S := by
  intro i hi
  rw [Block.rad_sq h (short_zero ..), Block.ang_sq h (normal_zero ..) hi,
    h.jac_eq (zero_le_one.trans hr) hz]
  exact hl.distortion_ak hb hr hz (ang_axis hi)

lemma AlmostKahlerBlock.speed (h : AlmostKahlerBlock P R r z S) (hr : 1 ≤ r) (hs : r ≤ reach R)
    (hz : ‖z‖ = 1)
    (hl : ScaleConditions δ C Cm CM R) (hb : ProfileBound P C) (i : Fin 3) (hi : i ≠ 0) :
    ‖S (ang i)‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [Block.ang_sq h (normal_zero ..) hi, one_pow]
  exact hl.short_sq hb hr hs hz (ang_axis hi)

/-- Pointwise form in taper, in terms of radial parameters. -/
def CornerChartBlock (β m : ℝ) (M : ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
  Block (fun a b => Complex.mk (-(β*a)) (m*(b/2))) (fun u v => M (u,v))

variable {β m : ℝ} {M : ℝ × ℝ →L[ℝ] ℝ × ℝ}

lemma CornerChartBlock.unique (h : CornerChartBlock β m M S) (h' : CornerChartBlock β m M S') :
    S = S' :=
  Block.unique h h'

private lemma det_two (M : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    areaR (M (1,0)) (M (0,1)) = M.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_conj _ (LinearEquiv.finTwoArrow ℝ ℝ).symm,
    ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply]
  rfl

private lemma n_zero (β m : ℝ) : Complex.mk (-(β*0)) (m*(0/2)) = 0 := by
  apply Complex.ext <;> simp

lemma CornerChartBlock.jac_eq (h : CornerChartBlock β m M S) (hb : 0 ≤ β) (hm : 0 ≤ m)
    (hd : 0 ≤ M.det) :
    jac S = β * (m/2) * M.det := by
  rw [jac, Block.signedJac_eq h (n_zero ..), det_two]
  have e :
      complexArea (Complex.mk (-(β*1)) (m*(0/2))) (Complex.mk (-(β*0)) (m*(1/2))) =
        -(β * (m/2)) := by simp only [complexArea]; ring
  rw [e, neg_mul, abs_neg, abs_of_nonneg (by positivity)]

lemma CornerChartBlock.distortion (h : CornerChartBlock β m M S)
    (hl : ScaleConditions δ C Cm CM R) (hr : 0 ≤ r)
    (hb : 0 ≤ β) (hm : 0 ≤ m) (hd : 0 ≤ M.det)
    (hv : β ≤ 1 + exp (0.75 * R)) (hrm : r ≤ Cm * m) (hM : ‖M‖^2 ≤ CM * M.det) :
    Distortion R r S := by
  intro i hi
  rw [h.jac_eq hb hm hd, Block.rad_sq h (map_zero M), Block.ang_sq h (n_zero ..) hi]
  have e : ‖Complex.mk (-(β*1)) (m*(0/2))‖^2 = β^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp; ring
  rw [e]
  exact hl.distortion_taper hr hb hm hd hv hrm hM (ang_axis hi)

/-- Overlap of the two formulas on the flat part of the taper. -/
lemma CornerChartBlock.ak (h : CornerChartBlock 1 (2*π*r) M S)
    (hM : ∀ u v, M (u,v) = (k R * mixC u v, k R * mixF u v))
    (hr : 0 ≤ r) (hs : r ≤ 10) (hz : ‖z‖ = 1) : AlmostKahlerBlock P R r z S := by
  intro v
  simp only [h v, hM, normal_flat hr hs hz, short_flat hr hs hz,
    one_mul, show 2*π*r*(v.2 0/2) = π*r*v.2 0 by ring]

/-! ### Arithmetic of the lift
Suppose A is the second coordinate of a local lift through the cap
double. On our annulus, A=u+y where 2u=x. Then z=e(u)=e(A)e(−y).
For tangent vector (dr,vx,vy,vz), the lifted momentum p of the raw
chart and its variation are
 p = k e(A) ζ = k r z,
 dp = k e(A) (dζ + 2π i ζ dA) = k z (dr + iπr vx).
-/

lemma lifted_dp (R r dr vx vy : ℝ) (eA eNY : ℂ) :
    let ζ := (r:ℂ) * eNY
    let dζ := eNY * Complex.mk dr (2*π*r*(-vy))
    let dA := vx/2 + vy
    let z := eA * eNY
    (k R:ℂ) * eA * (dζ + (↑(2*π):ℂ) * Complex.I * ζ * dA) =
      k R • (z * Complex.mk dr (π*r*vx)) := by
  simp only
  rw [show Complex.mk dr (π*r*vx) = Complex.mk dr (2*π*r*(-vy)) +
        ↑(2*π) * Complex.I * (r:ℂ) * ((vx/2+vy:ℝ):ℂ) from ?_]
  · rw [Complex.real_smul]
    ring
  · apply Complex.ext <;> simp
    ring

lemma normalize (P : CornerProfile) (R r : ℝ) (z p dp : ℂ) (dr vx u v : ℝ)
    (hp : p = k R • (r • z)) (hdp : dp = k R • (z * Complex.mk dr (π*r*vx))) :
    concat (z * Complex.mk (-(dp.re / P.scaledLength R p.re)) (dp.im / P.scaledLength R p.im))
      (P.scaledLength R p.re * mixC u v, P.scaledLength R p.im * mixF u v) =
    concat (normal P r z dr vx) (short P R r z u v) := by
  have hk := (k_pos R).ne'
  rw [hp, hdp]
  simp only [normal, short, Complex.smul_re, Complex.smul_im, smul_eq_mul, H_eq_shape,
    mul_div_mul_left _ _ hk, neg_div]

lemma alpha_lift (R r : ℝ) (z p : ℂ) (u v : ℝ) (hp : p = k R • (r • z)) :
    p.re * mixC u v + p.im * mixF u v = potential R r z u v := by
  rw [hp]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, potential]

open scoped ComplexConjugate in
lemma flat_normal (R : ℝ) (eA ζ dζ dp : ℂ) (dA : ℝ) (he : ‖eA‖ = 1)
    (hdp : dp = (k R:ℂ) * eA * (dζ + (↑(2*π):ℂ) * Complex.I * ζ * dA)) :
    eA * Complex.mk (-(dp.re / k R)) (dp.im / k R) =
      -conj dζ + Complex.I * (π:ℂ) * conj ζ * ((2*dA:ℝ):ℂ) := by
  have he' : eA * conj eA = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, he]; norm_num
  let q := eA * (dζ + (↑(2*π):ℂ) * Complex.I * ζ * dA)
  have hd : dp = k R • q := by rw [hdp, mul_assoc, Complex.real_smul]
  have h : Complex.mk (-(dp.re / k R)) (dp.im / k R) = -conj q := by
    rw [hd]
    apply Complex.ext <;> simp [(k_pos R).ne']
  rw [h]
  unfold q
  rw [map_mul, mul_neg, ← mul_assoc, he', one_mul]
  push_cast
  simp [map_ofNat]
  ring

end Yamabe.Surgery.Drilling.HolonomyTransfer

end

end OAI
