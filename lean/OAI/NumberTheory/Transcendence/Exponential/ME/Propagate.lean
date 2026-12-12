module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Costs
public import Mathlib.Algebra.Order.Floor.Div

/-! # Arithmetic propagation

Given the denominator bound, the jets vanish to high order at the
high point, hence throughout the Galois orbit. The target order is

  ceil(k * depth / orbit size)

so we get the same total amount of vanishing regardless of orbit size.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Real Filter PowerSeries

/-- Denominator bound statement (proved separately). -/
def DenTheorem := ∀ m : ℕ, 0 < m → ∀ᶠ p in large, DenOK m p

namespace Seed

variable {θ : ℂ} (S : Seed θ) (p : Param) {n : ℕ}

structure Ready (hn : 0 < n) : Prop where
  low : p.depth ≤ n
  high : n ≤ 2*p.depth
  good : S.Good hn
  den : ∃ m, (S.highState hn).Clears m ∧ DenOK m p
  count : S.count hn ≤ p.depth^2
  arch (l : ℕ) : sizeBound n ^ (4*l+22*(p.k+p.d)) ≤ exp (cost p l)
  budget (l : ℕ) (h : S.count hn * l < p.k*p.depth) :
    (1 + S.reps.card * (S.count hn:ℝ)) * (3 * cost p l) < (p.1:ℝ)^43 * p.k

lemma eventual_ready (D : DenTheorem) :
    ∀ᶠ p in large, ∀ n : ℕ, p.depth ≤ n → n ≤ 2*p.depth → ∀ hn : 0 < n, S.Ready p hn := by
  obtain ⟨m, hm, hc⟩ := S.state_clears
  obtain ⟨a, ha⟩ := eventually_atTop.mp S.eventually_good
  filter_upwards [depth_large.eventually (eventually_ge_atTop a), D m hm, eventual_count 1,
    eventual_shape, eventual_arch, eventual_budget S.reps.card]
      with p hp hd hcount hshape harch hbudget n hl hu hn
  refine ⟨hl, hu, ha n (hp.trans hl) hn, ⟨m, hc n (Hecke.high hn), hd⟩, ?_, harch n hn hu,
    hbudget n hn hu _ (S.count_pos hn) (S.count_le hn)⟩
  have h : p.1 ≤ p.depth :=
    le_self_pow₀ ((show 1 ≤ (2:ℕ) by decide).trans hshape.1) (by decide)
  have ht := hcount n hn hu
  rw [one_mul] at ht
  rw [pow_two]
  exact (S.count_le hn).trans (ht.trans (Nat.mul_le_mul_right _ h))

variable {S p} {hn : 0 < n}

private lemma vanishing {Q : p.ArrayCoeff} (ready : S.Ready p hn)
    (hd : p.Deep 1 (S.V p.1) θ Q) {r} (hr : r < p.tests) {l : ℕ}
    (hl : S.count hn*l < p.k*p.depth)
    (ho : l ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn))) :
    coeff l ((S.highState hn).testSeries Q r) = 0 := by
  obtain ⟨m, clears, ok⟩ := ready.den
  obtain ⟨d, dpos, dbd, hint⟩ := ok _ clears Q r l
  by_contra hne

  let f (X : Tuple) := d * coeff l ((S.state n X).testSeries Q r)
  have hf (σ) (h : S.Fixes σ) (X) : σ (f X) = f (σ ∘ X) := by
    unfold f; rw [map_mul, map_natCast, FrameState.map_coeff_testSeries,
      S.map_state _ _ h]

  have bound (σ : ℂ ≃ₐ[ℚ] ℂ) : ‖σ (f (S.highTuple hn))‖ ≤ exp (3 * cost p l) := by
    unfold f
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have he := jet_bound ready.good hd hr l σ
    refine (mul_le_mul dbd (he.trans (mul_le_mul_of_nonneg_left (ready.arch l)
      (exp_pos _).le)) (norm_nonneg _) (exp_pos _).le).trans ?_
    have : (p.1:ℝ)^2 * p.k ≤ cost p l := by unfold cost; gcongr; simp
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith

  have small : ‖f (S.highTuple hn)‖ ≤ exp (3 * cost p l - (p.1:ℝ)^43 * p.k) := by
    unfold f
    rw [norm_mul, Complex.norm_natCast]
    have he := jet_small ready.good hd hr ready.low ready.high l ho
    refine (mul_le_mul dbd (he.trans (mul_le_mul_of_nonneg_left (ready.arch l)
      (exp_pos _).le)) (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith [cost_nonneg p l]

  have product := S.orbit_product hn f hf hint
    (mul_ne_zero (by exact_mod_cast dpos.ne') hne)
    (one_le_exp (mul_nonneg (by norm_num) (cost_nonneg p l))) bound
  refine product.not_gt ((mul_le_mul_of_nonneg_right small
    (pow_nonneg (exp_pos _).le _)).trans_lt ?_)
  rw [← exp_nat_mul, ← exp_add, exp_lt_one_iff, Nat.cast_mul]
  linarith [ready.budget l hl]

def target (S : Seed θ) (p : Param) (hn : 0 < n) := (p.k * p.depth) ⌈/⌉ S.count hn

lemma target_total (S : Seed θ) (p : Param) (hn : 0 < n) :
    p.k*p.depth ≤ S.count hn * S.target p hn :=
  (gc_mul_ceilDiv (S.count_pos hn)).le_u_l _

lemma Ready.large (ready : S.Ready p hn) : p.k ≤ S.target p hn * p.depth^2 := by
  have h1 : 0 < p.depth := by have := ready.high; omega
  calc
    _ ≤ p.k*p.depth := Nat.le_mul_of_pos_right _ h1
    _ ≤ _ := (S.target_total p hn).trans (by rw [mul_comm]; gcongr; exact ready.count)

theorem high_vanish (ready : S.Ready p hn)
    {Q : p.ArrayCoeff} (hd : p.Deep 1 (S.V p.1) θ Q) {r} (hr : r < p.tests) :
    S.target p hn ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn)) := by
  rw [high_order_iff ready.good]
  intro l hl
  induction l using Nat.strong_induction_on with
  | h l ih =>
    refine vanishing ready hd hr ?_ ?_
    · exact lt_of_not_ge ((gc_mul_ceilDiv (S.count_pos hn) _ _).not.mp hl.not_ge)
    · rw [high_order_iff ready.good]
      exact fun i hi => ih i hi (hi.trans hl)

end Seed
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
