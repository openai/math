module

public import OAI.NumberTheory.Langlands.Price.LinearDisk.LinearAPI
public import OAI.NumberTheory.Langlands.Price.RiseDef
public import OAI.NumberTheory.Langlands.Price.TangentDef
import OAI.NumberTheory.Langlands.Price.SupportingSlope
import OAI.NumberTheory.Langlands.Price.Tangent
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Vertical rise, sharp affine estimate

From the disk bound to square speed via the tangent and narrow cuts;
from square speed to the finite difference estimate via SupportingSlope.
-/

namespace OAI.NumberTheory.Langlands.Price

open scoped Real
variable {C : TriCat.{0}}

private theorem disk_ineq {s m : ℝ} {T : ℂ}
    (h : ‖(m : ℂ) - ↑(2*s)*T‖ ≤ m) (k : ℝ) :
    2*k*s*‖T‖ ≤ k^2*m + s*T.re := by
  have hm := (norm_nonneg _).trans h
  have hre := (Complex.re_le_norm _).trans h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im] at hre hsq
  have ht : 0 ≤ s*T.re := by linarith
  have ht2 : (s*‖T‖)^2 ≤ m*(s*T.re) := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    linarith
  apply le_of_sq_le_sq _ (add_nonneg (by positivity) ht)
  linarith [mul_le_mul_of_nonneg_left ht2 (sq_nonneg (2*k)), sq_nonneg (k^2*m-s*T.re)]

private theorem disk_dual {P : Price C} {W : C → ℂ} {s k : ℝ}
    (hw : P.BddCharge W) (hdisk : ∀ X, ‖P.Z X - ↑(2*s)*W X‖ ≤ P.mass X)
    (hs : 0 < s) (hk : 0 ≤ k) (X : C) :
    2*k*s*‖W X‖ ≤ k^2*P.mass X + s*(P.tangent W X).re := by
  obtain ⟨K, hK, hb⟩ := hw.bound
  rw [← sub_nonpos]
  apply P.nonpos_of_narrow
    (fun Y => 2*k*s*‖W Y‖ - (k^2*P.mass Y + s*(P.tangent W Y).re))
    (2*k*s * (2*π*K))
  · intro p A Y B t
    rw [hw.charge t.ext, P.mass_split t, hw.tangent_split t, Complex.add_re]
    linarith [mul_le_mul_of_nonneg_left (norm_add_le (W A) (W B))
      (by positivity : 0 ≤ 2*k*s)]
  · intro d p Y hd _ hy
    have ht : ‖W Y‖ - ‖P.tangent W Y‖ ≤ 2 * π * d * (K * P.mass Y) := by
      rw [show ‖W Y‖ = ‖ray (-p) * W Y‖ by simp]
      apply (norm_sub_norm_le _ _).trans
      rw [norm_sub_rev]
      exact hw.norm_tangent_sub_le hK hb hd.le ⟨P.high_ge hy.1, hy.2⟩
    have hball : ‖(P.mass Y : ℂ) - ↑(2*s)*P.tangent W Y‖ ≤ P.mass Y := by
      have h := (P.bddCharge.sub (hw.mul ↑(2*s))).norm_tangent_le (K := 1)
        (fun A => by rw [one_mul]; exact hdisk A) Y
      rwa [P.bddCharge.tangent_sub (hw.mul _), P.tangent_mul, P.tangent_Z, one_mul] at h
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*k*s), disk_ineq hball k]

public theorem BddCharge.disk_speed {P : Price C} {W : C → ℂ} {s : ℝ}
    (hw : P.BddCharge W) (hdisk : ∀ X, ‖P.Z X - ↑(2*s)*W X‖ ≤ P.mass X)
    (hs : 0 < s) (X : C) :
    0 ≤ (P.tangent W X).re ∧ s*‖W X‖^2 ≤ P.mass X * (P.tangent W X).re := by
  constructor
  · have := disk_dual hw hdisk hs (le_refl 0) X
    exact nonneg_of_mul_nonneg_right (by simpa using this) hs
  · rcases (P.mass_nonneg X).eq_or_lt with h | h
    · obtain ⟨K, _, hK⟩ := hw.bound
      have := hK X
      rw [← h, mul_zero] at this
      rw [le_antisymm this (norm_nonneg _), ← h]
      simp
    · have := disk_dual hw hdisk hs (by positivity : 0 ≤ s * ‖W X‖ / P.mass X) X
      field_simp at this
      linarith

public structure VerticalLine (P : ℝ → Price C) (W : C → ℂ) : Prop where
  charge ⦃s t : ℝ⦄ : 0 < s → 0 < t → ∀ X, (P t).Z X = (P s).Z X + ↑(t-s)*W X
  disp ⦃s t : ℝ⦄ : 0 < s → 0 < t → (P s).Disp (P t) 1
  disk ⦃s : ℝ⦄ : 0 < s → ∀ X, ‖(P s).Z X - ↑(2*s)*W X‖ ≤ (P s).mass X

namespace VerticalLine

variable {P : ℝ → Price C} {W : C → ℂ} (h : VerticalLine P W) {s : ℝ}
include h

public theorem bddCharge (hs : 0 < s) : (P s).BddCharge W := by
  have hw : IsCharge W := by
    have heq : W = fun X => (P 2).Z X - (P 1).Z X := by
      funext X
      rw [h.charge one_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [heq]
    intro A X B t
    dsimp only
    rw [(P 2).isCharge t, (P 1).isCharge t]
    ring
  apply BddCharge.of_bound (K := s⁻¹) hw
  intro X
  rw [← div_eq_inv_mul, le_div_iff₀ hs]
  have h1 := (norm_sub_le ((P s).Z X) ((P s).Z X - ↑(2*s)*W X)).trans
    (add_le_add ((P s).norm_Z_le_mass X) (h.disk hs X))
  rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  linarith

private theorem support (X : C) :
    SupportingSlope (fun t => (P t).mass X) (fun t => ((P t).tangent W X).re) := by
  intro s t hs ht
  have heq : (P t).Z = fun Y => (P s).Z Y + ↑(t-s)*W Y := funext (h.charge hs ht)
  have hm := (h.bddCharge hs).mul ↑(t-s)
  have hv : (P s).BddCharge (P t).Z := by rw [heq]; exact (P s).bddCharge.add hm
  have hi := (h.disp hs ht).tangent_le le_rfl hv X
  rw [heq, (P s).bddCharge.tangent_add hm, tangent_Z, tangent_mul, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hi
  linarith

public theorem nonneg (hs : 0 < s) (X : C) : 0 ≤ ((P s).tangent W X).re :=
  ((h.bddCharge hs).disk_speed (h.disk hs) hs X).1

public theorem mono {t : ℝ} (hs : 0 < s) (hst : s ≤ t) (X : C) :
    (P s).mass X ≤ (P t).mass X :=
  sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hst) (h.nonneg hs X)).trans
    (h.support X hs (hs.trans_le hst)))

public theorem secant {t u : ℝ} (hs : 0 < s) (hst : s ≤ t) (htu : t ≤ u) (X : C) :
    (u-s)*((P t).mass X - (P s).mass X) ≤ (t-s)*((P u).mass X - (P s).mass X) :=
  (h.support X).secant hs hst htu

public theorem charge_le {t : ℝ} (hs : 0 < s) (hst : s ≤ t) (X : C) :
    ‖(P t).Z X - (P s).Z X‖ ≤
      √(2 * ((P t).mass X^2 - (P s).mass X^2) * ((√t-√s)/(√t+√s))) := by
  have hr : SupportingSlope (fun u => u*‖W X‖) (fun _ => ‖W X‖) :=
    fun _ _ _ _ => by rw [sub_mul]
  rw [h.charge hs (hs.trans_le hst), add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, ← abs_norm (W X), ← abs_mul, sub_mul]
  exact (h.support X).speed (fun _ _ => mass_nonneg _ X) hr
    (fun _ hu => ((h.bddCharge hu).disk_speed (h.disk hu) hu X).2) hs hst

public theorem test_le {t : ℝ} (hs : 0 < s) (hst : s ≤ t) (p : ℝ) (X : C) :
    |(P t).r p X - (P s).r p X| ≤
      √(2 * ((P t).mass X^2 - (P s).mass X^2) * ((√t-√s)/(√t+√s))) := by
  have hr : SupportingSlope (fun u => (P u).r p X)
      (fun u => turnIm p (W ((P u).piece p (p+1) X))) := by
    intro u v hu hv
    change _ ≤ _ - turnIm p ((P u).Z _)
    rw [le_sub_iff_add_le', ← turnIm_ofReal_mul, ← turnIm_add,
      ← h.charge hu hv]
    exact (h.disp hu hv).sends.turnIm_le_r le_rfl C.exact_id p X
  apply (h.support X).speed (fun _ _ => mass_nonneg _ X) hr _ hs hst
  intro u hu
  have hb := h.bddCharge hu
  let Y := (P u).piece p (p+1) X
  calc
    _ ≤ u * ‖W Y‖^2 := by
      rw [← sq_abs]
      gcongr
      exact abs_turnIm_le ..
    _ ≤ (P u).mass Y * ((P u).tangent W Y).re := (hb.disk_speed (h.disk hu) hu Y).2
    _ ≤ _ := by
      apply mul_le_mul ((P u).mass_piece_le ..) _ (h.nonneg hu _) (mass_nonneg _ _)
      rw [hb.tangent_split ((P u).cut p X),
        hb.tangent_split ((P u).cut (p+1) ((P u).upper p X)),
        Complex.add_re, Complex.add_re]
      exact (le_add_of_nonneg_left (h.nonneg hu _)).trans
        (le_add_of_nonneg_right (h.nonneg hu _))

omit h in
private theorem simplify {m M t : ℝ} (hm : 0 ≤ m) (hM : m ≤ M) (hs : 0 < s) :
    √(2 * (M^2 - m^2) * ((√t-√s)/(√t+√s))) ≤ 2 * √(M * (M-m)) := by
  have ht : (√t-√s)/(√t+√s) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.sqrt_nonneg s]
  rw [show (2:ℝ)*√(M*(M-m)) = √(2^2*(M*(M-m))) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  refine (mul_le_of_le_one_right (by nlinarith) ht).trans ?_
  linarith [sq_nonneg (M-m)]

public theorem rise : Rise P 2 where
  K_nonneg := by norm_num
  mono _ _ := h.mono
  charge _ _ hs hst X := (h.charge_le hs hst X).trans
    (simplify (mass_nonneg _ _) (h.mono hs hst X) hs)
  test _ _ hs hst p X := (h.test_le hs hst p X).trans
    (simplify (mass_nonneg _ _) (h.mono hs hst X) hs)
  speed s _ u hs hst htu X := (h.secant hs hst htu X).trans (by
    rw [mul_comm (2:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      linarith [mass_nonneg (P s) X, mass_nonneg (P u) X]) (sub_nonneg.mpr hst))

end VerticalLine

open Complex Filter Topology

public theorem verticalLine_linear [LinearDisk] {P : ℂ → Price C}
    (h : IsPolyOn P uhp 1) (x : ℝ) :
    ∃ W, VerticalLine (fun t => P ⟨x,t⟩) W := by
  obtain ⟨F, hF⟩ := h
  have hz : ∀ z : ℂ, 0 < z.im → ∀ X,
      (P z).Z X = (F X).coeff 0 + (F X).coeff 1 * z := by
    intro z hz X
    rw [← hF.eval hz, Polynomial.eval_eq_sum_range'
      (show (F X).natDegree < 2 from Nat.lt_succ_of_le (hF.deg X))]
    simp [Finset.sum_range_succ]
  have hd : ∀ z : ℂ, 0 < z.im → ∀ X, deriv (fun w => (P w).Z X) z = (F X).coeff 1 := by
    intro z hpos X
    have hr : HasDerivAt (fun w => (F X).coeff 0 + (F X).coeff 1 * w)
        ((F X).coeff 1) z := by
      simpa using ((hasDerivAt_id' z).const_mul ((F X).coeff 1)).const_add ((F X).coeff 0)
    apply (hr.congr_of_eventuallyEq ?_).deriv
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hpos)] with w hw
    exact hz w hw X
  refine ⟨fun X => I * (F X).coeff 1, ?_, ?_, ?_⟩
  · intro s t hs ht X
    rw [hz _ ht, hz _ hs,
      show (⟨x,t⟩ : ℂ) = (⟨x,s⟩ : ℂ) + ↑(t-s)*I by apply Complex.ext <;> simp]
    ring
  · intro s t hs ht
    refine (LinearDisk.disp hF.isPolyOn (z := ⟨x,s⟩) (w := ⟨x,t⟩) hs ht rfl).mono ?_
    rw [div_le_one Real.pi_pos]
    exact (Real.arcsin_le_pi_div_two _).trans (half_le_self Real.pi_pos.le)
  · intro s hs X
    have h0 : 0 < (⟨x,s⟩ : ℂ).im := hs
    have h := LinearDisk.initial hF.isPolyOn h0 X
    rw [hd _ h0, ofReal_one, mul_one, one_mul] at h
    rw [show ∀ v : ℂ, ‖v‖ = ‖I*v‖ by simp]
    refine le_trans (le_of_eq ?_) h
    congr 1
    simp only [ofReal_mul, ofReal_ofNat]
    linear_combination -(2 * (s : ℂ) * (F X).coeff 1) * I_sq

public theorem Rise.linear [LinearDisk] {P : ℂ → Price C}
    (h : IsPolyOn P uhp 1) (x : ℝ) : Rise (fun t => P ⟨x,t⟩) 2 := by
  obtain ⟨_, hs⟩ := verticalLine_linear h x
  exact hs.rise

end OAI.NumberTheory.Langlands.Price
