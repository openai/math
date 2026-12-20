module

public import Mathlib.Analysis.Real.Pi.Bounds

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.AbsMax

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveExpansion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Manifold
open UpperHalfPlane
open Real (pi)
open Metric

open Matrix
open scoped MatrixGroups

def skew (N : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; -(N:ℤ), 1], by simp [det_fin_two_of]⟩

/-- Radius for q-expansion variable. -/
def circleR (N : ℕ) : ℝ := Real.exp (-(2*pi / N^6))

variable {N : ℕ}
lemma sphere_arc {z : ℂ} (hz : z ∈ sphere 0 (circleR N)) : ‖z‖ = circleR N := by
  simpa [mem_sphere] using hz

variable [NeZero N]

lemma circleR_lt : circleR N < 1 := by
  rw [circleR,Real.exp_lt_one_iff, neg_lt_zero]
  have := level_pos N; have := Real.pi_pos
  positivity

lemma circleR_eq (τ : ℍ) :
    ‖q N τ‖ = circleR N ↔ τ.im = 1/N^5 := by
  rw [q, Function.Periodic.norm_qParam,circleR,Real.exp_injective.eq_iff]
  rw [show -(2*pi / N^6) = -2*pi*(1/N^5)/N by ring]
  rw [div_left_inj' (level_pos N).ne', mul_right_inj' (by
    rw [neg_mul]; exact neg_ne_zero.mpr (by positivity))]
  rfl

lemma pre_q {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ < 1) :
    ∃ τ : ℍ, q N τ = z :=
  ⟨⟨_,Function.Periodic.im_invQParam_pos_of_norm_lt_one (level_pos N) hz' hz⟩,
    Function.Periodic.qParam_right_inv (level_pos N).ne' hz⟩

lemma pre_q_circle {z : ℂ} (hz : ‖z‖ = circleR N) :
    ∃ τ : ℍ, q N τ = z ∧ τ.im = 1/N^5 := by
  obtain ⟨τ,rfl⟩ := pre_q (N:=N)
    (norm_ne_zero_iff.mp (hz ▸ (Real.exp_pos _).ne')) (hz ▸ circleR_lt)
  exact ⟨τ,rfl,(circleR_eq τ).mp hz⟩

open ModularGroup in
lemma arc_high {τ : ℍ} (hy : τ.im = 1/N^5) (hx : |τ.re - 1/N| ≤ 1/N^5) :
    (N:ℝ)^3/2 ≤ (skew N • τ).im := by
  have np := level_pos N
  rw [ModularGroup.im_smul_eq_div_normSq,
    le_div_iff₀ (Complex.normSq_pos.mpr (denom_ne_zero _ _))]
  have d : Complex.normSq (denom (skew N) τ) =
      N^2*((τ.re - 1/N)^2 + τ.im^2) := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [skew]
    field_simp; ring
  rw [d,hy]
  calc
    _ ≤ (N:ℝ)^3/2 * (N^2 * ((1/N^5)^2 + (1/N^5)^2)) := by
        rw [← sq_abs (τ.re - _)]
        gcongr
    _ = _ := by field_simp; ring

lemma arc_lift {z : ℂ} (hz : ‖z‖ = circleR N) :
    ∃ ζ : rootsOfUnity (N^6) ℂ, ∃ τ : ℍ, q N τ = (ζ.val:ℂ)*z ∧
      (N:ℝ)^3/2 ≤ (skew N • τ).im := by
  have np := level_pos N
  obtain ⟨t,rfl,hy⟩ := pre_q_circle hz
  let x := (1/N - t.re)*N^5
  let j := ⌊x⌋
  let h := (j:ℝ)/N^5
  let τ : ℍ := h +ᵥ t
  have hx : |τ.re - 1/N| ≤ 1/N^5 := by
    have e : τ.re - 1/N = (j-x)/N^5 := by
      simp [τ,h,x]; field_simp; ring
    rw [e,abs_div,abs_of_pos (pow_pos np _)]
    gcongr
    rw [abs_le]; constructor
    · linarith [Int.lt_floor_add_one x]
    · linarith [Int.floor_le x]
  let ζ := Complex.exp (2 * pi * Complex.I * h / N)
  have he : ζ ^ (N^6) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I j]
    congr 1
    dsimp only [h]
    push_cast
    have : (N:ℂ) ≠ 0 := by exact_mod_cast np.ne'
    field_simp
  refine ⟨rootsOfUnity.mkOfPowEq _ he, τ, ?_, arc_high (by simpa [τ] using hy) hx⟩
  change q N τ = ζ * q N t
  simp only [ζ,τ,q,Function.Periodic.qParam,coe_vadd, Complex.ofReal_natCast]
  rw [mul_add,add_div,Complex.exp_add]

lemma circle_max {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {B : ℝ} (hb : ∀ z, ‖z‖ = circleR N → ‖g z‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ circleR N) : ‖g z‖ ≤ B := by
  have hp : 0 < circleR N := Real.exp_pos _
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U:=closedBall 0 (circleR N)) isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    rw [isClosed_closedBall.closure_eq]
    exact hg.mono (closedBall_subset_ball circleR_lt)
  · rw [frontier_closedBall]
    exact fun z hz => hb z (sphere_arc hz)
    exact hp.ne'
  · exact subset_closure (by simpa using hz)

open Finset

lemma turn_norm {J : ℕ} [NeZero J] (ζ : rootsOfUnity J ℂ) (z : ℂ) :
    ‖(ζ.val:ℂ)*z‖ = ‖z‖ := by
  have : (ζ.val:ℂ)^J = 1 := by rw [← Units.val_pow_eq_pow_val,
    (show ζ.val^J = 1 from ζ.property), Units.val_one]
  rw [norm_mul,Complex.norm_eq_one_of_pow_eq_one this (NeZero.ne _), one_mul]

lemma around {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {B C : ℝ} {J : ℕ} [NeZero J]
    (hb : ∀ z, ‖z‖ = circleR N → ‖g z‖ ≤ Real.exp B)
    (hc : ∀ z, ‖z‖ = circleR N → ∃ ζ : rootsOfUnity J ℂ,
      ‖g ((ζ.val:ℂ)*z)‖ ≤ Real.exp (B-C)) :
    ‖g 0‖ ≤ Real.exp (B-C/J) := by
  classical
  let := Fintype.ofFinite (rootsOfUnity J ℂ)
  have card : Fintype.card (rootsOfUnity J ℂ) = J :=
    (Nat.card_eq_fintype_card.symm.trans (Complex.card_rootsOfUnity J))
  let G (z : ℂ) := ∏ ζ : rootsOfUnity J ℂ, g ((ζ.val:ℂ)*z)
  have h0 : ‖G 0‖ ≤ Real.exp (J*B-C) := by
    refine circle_max (N:=N) ?_ ?_ (by rw [norm_zero]; exact (Real.exp_pos _).le)
    · refine .fun_finsetProd fun i _ => hg.comp (by fun_prop) ?_
      intro z hz; simpa only [mem_ball_zero_iff,turn_norm] using hz
    · intro z hz
      obtain ⟨ζ,hζ⟩ := hc z hz
      unfold G; rw [norm_prod]
      calc
        _ ≤ ∏ i, Real.exp (B-(if i=ζ then C else 0)) := by
          apply prod_le_prod₀ (by intros; positivity)
          intro i _
          split
          · rename_i hi; exact hi ▸ hζ
          · rw [sub_zero]; exact hb _ ((turn_norm ..).trans hz)
        _ = _ := by simp [← Real.exp_sum,sum_sub_distrib,card]
  apply le_of_pow_le_pow_left₀ (NeZero.ne J) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul,mul_sub,mul_div_cancel₀ _ (level_pos J).ne']
  simpa [G,card] using h0


lemma high_q (hn : (10:ℝ) ≤ N) (τ : ℍ) (ht : (N:ℝ)^3/2 ≤ τ.im) :
    ‖q N τ‖ ≤ Real.exp (-(2*N^2)) * circleR N := by
  have np := level_pos N
  rw [q, Function.Periodic.norm_qParam,circleR,← Real.exp_add,Real.exp_le_exp,neg_mul,
    neg_mul,neg_div,← neg_add,neg_le_neg_iff]
  calc
    _ ≤ 2*(N:ℝ)^2 + 1 := by
        have hi : (10:ℝ)^6 ≤ (N:ℝ)^6 := by gcongr
        gcongr
        rw [div_le_one (by positivity)]
        linarith [Real.pi_lt_four]
    _ ≤ 3*N^2 := by nlinarith
    _ = 2*3*(N^3/2)/N := by field_simp
    _ ≤ _ := by gcongr; exact Real.pi_gt_three.le; exact ht

/-- Leading coefficient saved via rotating product. -/
lemma circle_gain (hn : (10:ℝ) ≤ N)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {m : ℕ} {A : ℝ} {f : ℍ → ℂ}
    (he : ∀ τ, f τ = q N τ ^ m * g (q N τ))
    (hi : ∀ τ, f (skew N • τ) = f τ)
    (hb : ∀ τ : ℍ, τ.im = 1/N^5 → ‖f τ‖ ≤ Real.exp A) :
    ‖g 0‖ ≤ Real.exp (A-m/N^4) := by
  let B := A+m*(2*pi/N^6)
  have hp : 0 < circleR N := Real.exp_pos _
  have bg (z) (hz : ‖z‖ = circleR N) : ‖g z‖ ≤ Real.exp B := by
    rw [← mul_le_mul_iff_right₀ (pow_pos hp m)]
    obtain ⟨τ,rfl,ht⟩ := pre_q_circle hz
    have b := hb τ ht
    rw [he,norm_mul,norm_pow,hz] at b
    refine b.trans ?_
    dsimp [circleR,B]
    rw [← Real.exp_nat_mul, ← Real.exp_add,mul_neg, neg_add_eq_sub,
      add_sub_cancel_right]
  let C := m * (2 * (N:ℝ)^2)
  refine (around (C:=C) (J:=N^6) hg bg ?_).trans ?_
  · intro z hz
    obtain ⟨ζ,τ,e,ht⟩ := arc_lift hz
    have H := high_q hn _ ht
    have H' := circle_max hg bg (H.trans (mul_le_of_le_one_left hp.le (by
      rw [Real.exp_le_one_iff,neg_nonpos]; positivity)))
    have E : ‖f τ‖ = circleR N^m*‖g ((ζ.val:ℂ)*z)‖ := by
      rw [he,e,norm_mul,norm_pow,turn_norm,hz]
    refine ⟨ζ,?_⟩
    rw [← mul_le_mul_iff_right₀ (pow_pos hp m),← E,← hi,he,norm_mul,norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) H m) H'
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_comm (Real.exp _),mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add,mul_neg,
      neg_add_eq_sub]
  · rw [Real.exp_le_exp,Nat.cast_pow]
    have np := level_pos N
    have : 2*pi/(N:ℝ)^6 ≤ 1/N^4 := by field_simp; nlinarith [Real.pi_lt_four]
    calc
      _ ≤ A + m*(1/(N:ℝ)^4) - C/N^6 := by dsimp [B]; gcongr
      _ = _ := by dsimp [C]; field_simp; ring

end OAI.NumberTheory.RankCircuits.XL.GK
