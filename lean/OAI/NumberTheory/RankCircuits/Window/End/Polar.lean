module

public import OAI.NumberTheory.RankCircuits.Window.End.Cancel

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Palette

variable (P : Palette)

lemma untilt (F : ℝ → ℝ) :
    ∫ a, P.f a.1 * F a.2 ∂P.law = ∫ x, F x ∂P.base := by
  rw [law, integral_prod_mul, P.int_f, one_mul]

lemma untilt_two {F : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ x y, |F x y| ≤ B) :
    ∫ a, P.ff a * F a.1.2 a.2.2 ∂P.two =
      ∫ x, ∫ y, F x y ∂P.base ∂P.base := by
  have m : Measurable (fun a : Two => F a.1.2 a.2.2) :=
    hm.fun_comp (f := fun a : Two => (a.1.2,a.2.2)) (by fun_prop)
  rw [integral_prod _ (P.intable_weighted m (fun _ => hb ..))]
  unfold ff
  simp_rw [mul_assoc, integral_const_mul]
  simp_rw [show ∀ x, (∫ a, P.f a.1 * F x a.2 ∂P.law) = ∫ y, F x y ∂P.base from
    fun _ => P.untilt _]
  exact P.untilt (fun x => ∫ y, F x y ∂P.base)

lemma mixedAvg_near (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d : ℝ) :
    |(∫ x, ∫ y, mixed S θ d (P.c x) (P.c y) ∂P.base ∂P.base) - P.mixedAvg S θ 1 d| ≤
      mass S d * (2 * (P.period * P.cap + P.period * P.cap)) := by
  rw [← P.untilt_two (by unfold Function.uncurry; fun_prop)
    (fun x y => mixed_bound S θ d (P.c x) (P.c y)), mixedAvg_int]
  simp_rw [div_one]
  rw [← integral_sub
    (P.intable_weighted (by fun_prop) (fun _ => mixed_bound ..))
    (P.intable_weighted (by fun_prop) (fun _ => mixed_bound ..))]
  simp_rw [← mul_sub]
  apply P.abs_weighted
  intro a
  rw [abs_sub_comm]
  exact (mixed_sub ..).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (P.C_sub _) (P.C_sub _)) (by norm_num))
    (mass_nonneg S d))

end Palette

private def coin : Measure ℝ :=
  (2:ENNReal)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

private lemma coin_prob : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma int_coin (f : ℝ → ℝ) : ∫ x, f x ∂coin = (f 0 + f 1)/2 := by
  rw [coin, integral_smul_measure, integral_add_measure, integral_dirac, integral_dirac,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  · ring
  all_goals exact integrable_dirac (by simp)

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

private lemma polar {X M B : ℝ} (hx : 1 ≤ X) (hM : 0 < M) (hm : mass S X ≤ M * exp (X/2))
    (h : ∀ P : Palette, P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) → |P.mixedAvg S θ 1 X| ≤ B)
    {a b : ℝ} (ha : a ∈ Set.Ioc 0 X) (hb : b ∈ Set.Ioc 0 X) :
    |mixed S θ X a b| ≤ 3*(B + 4*M*X) := by
  let f := mixed S θ X
  have hx₀ : 0 ≤ X := by linarith
  have step {u v : ℝ} (hu : u ∈ Set.Ioc 0 X) (hv : v ∈ Set.Ioc 0 X) :
      |(f u u + 2*f u v + f v v)/4| ≤ B + 4*M*X := by
    let P : Palette := {
      n := ⌈exp X⌉₊
      np := by positivity
      c := fun t => if t = 0 then u else v
      meas := measurable_const.ite (measurableSet_singleton _) measurable_const
      cap := X
      mem := by intro; split <;> assumption
      base := coin
      prob := coin_prob }
    have hcap : P.cap ≤ 4*X^4 := (le_self_pow₀ hx (by decide : 4 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
    have hn : P.n ≤ exp (2*X) := by
      apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
      rw [two_mul, exp_add]
      nlinarith only [hx, add_one_le_exp X]
    have hpe : exp (X/2) * P.period ≤ 1 := by
      rw [Palette.period, ← mul_div_assoc, div_le_one (by exact_mod_cast P.np)]
      exact (mul_le_of_le_one_right (exp_pos _).le
        (by norm_num [width])).trans
        ((exp_le_exp.mpr (by linarith only [hx])).trans (Nat.le_ceil _))
    have hnear := P.mixedAvg_near S θ X
    rw [show P.base = coin from rfl, int_coin, int_coin, int_coin,
      show P.c 0 = u by simp [P], show P.c 1 = v by simp [P],
      mixed_comm S θ X v u] at hnear
    have hbnd : mass S X * (2*(P.period*P.cap + P.period*P.cap)) ≤ 4*M*X := calc
      _ ≤ (M * exp (X/2)) * (2*(P.period*X + P.period*X)) :=
        mul_le_mul_of_nonneg_right hm (by have := P.period_pos; positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hpe (mul_nonneg hM.le hx₀)]
    unfold f
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h P hcap hn), abs_le.mp hnear,hbnd]
  change |f a b| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (step ha hb), abs_le.mp (step ha ha),
    abs_le.mp (step hb hb)]

theorem mixed_poly {χ : Color} (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : KernelFacts S) (hs : CellShort S θ χ) : MixedPoly S (colored θ χ) := by
  obtain ⟨n,h⟩ := angular_poly hS ht hf hs
  obtain ⟨M,hM,hm⟩ := hf.patch_mass
  have hg : PowGrowth (fun x => 3*(x^n + 4*M*x)) := by fun_prop
  obtain ⟨k,hk⟩ := hg
  apply mixedPoly_of_eventually S _ hf zero_le_one (n := k)
  filter_upwards [h, hk, eventually_ge_atTop 1] with X h hk hx a ha b hb
  have hx₀ := zero_le_one.trans hx
  rw [one_mul]
  rcases ha.1.eq_or_lt with e|ha'
  · subst a
    have he := mixed_neg_left S (colored θ χ) X 0 b
    rw [neg_zero] at he
    rw [show mixed S (colored θ χ) X 0 b = 0 by linarith only [he], abs_zero]
    positivity
  rcases hb.1.eq_or_lt with e|hb'
  · subst b
    have he := mixed_neg_right S (colored θ χ) X a 0
    rw [neg_zero] at he
    rw [show mixed S (colored θ χ) X a 0 = 0 by linarith only [he], abs_zero]
    positivity
  exact (polar hx hM (hm X) h ⟨ha',ha.2⟩ ⟨hb',hb.2⟩).trans
    (((le_abs_self _).trans hk).trans (by gcongr; linarith only))

end OAI.NumberTheory.RankCircuits.Window
