module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Seed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real Filter
namespace Coarse

variable {C y t M X K : ℝ} {R : Region}

def fee (C t M g d : ℝ) :=
  C*g^4*(d + exp (-g) + M⁻¹) + C*(t+g)

lemma step (law : Hard R M C (fun g => C*(t+g))) (hC : 1 ≤ C)
    {x d g : ℝ} (r : Reach R x d) (hg : C ≤ g) (hd : 0 ≤ d) :
    Reach R (x + fee C t M g d) (exp (-g)) := by
  rw [fee, ← add_assoc]
  exact r.hard law hC hg hd

lemma first (hC : 1 ≤ C) (ht : C ≤ t) (hm : M⁻¹ ≤ 1) :
    fee C t M C (404*C*t) ≤ (406*C^6 + 2*C)*t := by
  have h1 : 1 ≤ t := hC.trans ht
  have he : exp (-C) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hi := one_le_mul_of_one_le_of_one_le hC h1
  unfold fee
  calc
    _ ≤ C*C^4*(404*C*t + C*t + C*t) + C*(t+t) := by
        have he' := he.trans hi
        have hm' := hm.trans hi
        gcongr
    _ = _ := by ring

lemma second (hC : 1 ≤ C) (hy : C ≤ y) (hyt : y ≤ t) (ht : y^4=t) (hm : M⁻¹ ≤ 1) :
    fee C t M y (exp (-C)) ≤ 5*C*t := by
  have h1 : 1 ≤ t := by linarith
  have he : exp (-C) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have he' : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [fee, ht]
  calc
    _ ≤ C*t*(1+1+1) + C*(t+t) := by gcongr
    _ = _ := by ring

lemma third (h : Large C y) (hyt : y ≤ t) (ht : y^4=t) (hm : M⁻¹ ≤ exp (-y)) :
    fee C t M (10*t) (exp (-y)) ≤ 14*C*t := by
  obtain ⟨ci,cy,ten,rate⟩ := h
  have h1 : 1 ≤ t := by linarith
  have he : exp (-(10*t)) ≤ exp (-y) := exp_le_exp.mpr (by linarith)
  have hprod : (10*t)^4*exp (-y) ≤ t := by
    refine le_trans ?_ h1
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    calc
      _ ≤ (y*t)^4 := by gcongr
      _ = y^20 := by rw [← ht]; ring
      _ ≤ _ := rate
  unfold fee
  linear_combination C*(10*t)^4*he + C*(10*t)^4*hm + 3*C*hprod

def factor (C : ℝ) := 122*C + 406*C^6

lemma run (h : Large C y) (ht : y^4=t) (hm : exp (t/10) ≤ M)
    (hx : 0 ≤ X) (hk : 1 ≤ K) (hxt : X ≤ C*t) (hkt : K ≤ C*t)
    (seed : Seed R X K) (law : Hard R M C (fun g => C*(t+g))) :
    Reach R (factor C*t) (exp (-10*t)) := by
  have ci := h.ci
  have cy := h.cy
  have ten := h.ten
  have hy2 : y^2 ≤ t := by rw [← ht]; exact pow_le_pow_right₀ (by linarith) (by decide)
  have hy : y ≤ t/10 := by nlinarith only [hy2,ten]
  have hyt : y ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hm' : M⁻¹ ≤ exp (-y) := by
    rw [exp_neg]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr hy).trans hm)
  have hm1 : M⁻¹ ≤ 1 := hm'.trans (exp_le_one_iff.mpr (by linarith))
  have r0 : Reach R (101*C*t) (404*C*t) := by
    apply (seed.integrate hk hx 2 (by norm_num)).mono <;> push_cast
    · linear_combination 51*hxt + 50*hkt
    · linear_combination 204*hxt + 200*hkt
  have r1 := step law ci r0 le_rfl (by positivity)
  have r2 := step law ci r1 cy (by positivity)
  have r3 := step law ci r2 (by linarith : C ≤ 10*t) (by positivity)
  rw [neg_mul]
  refine r3.mono ?_ le_rfl
  unfold factor
  linarith only [first ci (cy.trans hyt) hm1, second ci cy hyt ht hm1, third h hyt ht hm']

theorem main (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ᶠ t : ℝ in atTop, ∀ M : ℝ, exp (t/10) ≤ M →
      ∀ R X K, 0 ≤ X → X ≤ C*t → 1 ≤ K → K ≤ C*t →
      Seed R X K →
      Hard R M C (fun g => C * (t + g)) →
      Reach R (D*t) (exp (-10*t)) := by
  refine ⟨factor C, by unfold factor; linarith [show 0 ≤ C^6 by positivity], ?_⟩
  have large : ∀ᶠ t in atTop, Large C (sqrt (sqrt t)) :=
    (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop).eventually (large_eventually hC)
  filter_upwards [large,eventually_ge_atTop 0] with t h ht
  intro M hm R X K hx hxt hk hkt seed law
  exact run h (by rw [show 4=2*2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg t), sq_sqrt ht])
    hm hx hk hxt hkt seed law
