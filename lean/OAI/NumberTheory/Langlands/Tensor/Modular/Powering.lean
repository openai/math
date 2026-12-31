module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Saved
public import OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic
public import OAI.NumberTheory.Langlands.Tensor.PoweringAPI
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-!
# Powering from ordinary spectrum

We do not impose any bit-cost control on restriction witnesses
given by ordinary comparison.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

open Filter

variable {X α β K : Type} [Field K]
  [Finite X] [Nonempty X]

private theorem two_ne_zero_test : (2 : Test X K) ≠ 0 := by
  let := Fintype.ofFinite X
  rw [show (2 : Test X K) = ↑(2 : ℕ) by simp,
    Test.cast_def Finset.univ Finset.univ_nonempty Finset.mem_univ]
  exact mt Test.mk_eq_zero.mp (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)

variable [SpectrumAPI]

private theorem block_of_spectrum {x y : Test X K} (hy : y ≠ 0)
    (k : ℕ) (h : ∀ p ∈ spectrum X K 1, p x ≤ p y + ↑(k * Real.log 2)) :
    ∃ n : ℕ, 0 < n ∧ Saved (x^n) (y^n) ((1+k)*n) := by
  have cmp (p) (hp : p ∈ spectrum X K 1) : p x ≤ p (2^k * y) := by
    rw [hp.1.toWeakLaw.mul, hp.1.toWeakLaw.pow, hp.2, one_mul, add_comm]
    simpa only [WithBot.coe_mul, WithBot.coe_natCast] using h p hp
  obtain ⟨n, m, hn, hm, budget, hxy⟩ :=
    SpectrumAPI.ordinary_rules.compare_asymptotic zero_lt_one
      (mul_ne_zero (pow_ne_zero k two_ne_zero_test) hy) (fun p hp _ => cmp p hp)
      (Real.log 2) (Real.log_pos (by norm_num))
  have size : (m : ℝ) ≤ (2 : ℝ)^(n : ℝ) := by
    rwa [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by norm_num)]
  have peel : Saved (2^k * y) y k := by
    simpa using Saved.cast (y := y) (r := k) (2^k) (by simp)
  exact ⟨n, hn, by
    rw [add_mul, one_mul]
    exact Saved.trans ⟨m, size, hxy⟩ (peel.pow n)⟩

variable [NumberField K] [Finite α] [Finite β] {A : Format X α} {B : Format X β}
  {t : α → K} {u : β → K}

theorem Cheap.of_spectrum (hu : Test.mk B u ≠ 0)
    (k : ℕ) {r : ℝ} (lt : 1+k < r)
    (h : ∀ p ∈ spectrum X K 1,
      p.eval A t ≤ p.eval B u + ↑(k * Real.log 2)) :
    Cheap A t B u r := by
  obtain ⟨n, hn, s⟩ := block_of_spectrum (x := Test.mk A t) hu k h
  rw [← Test.mk_pow, ← Test.mk_pow] at s
  have ltn := mul_lt_mul_of_pos_right lt (show (0 : ℝ) < n by positivity)
  obtain ⟨b, lo, hi⟩ := exists_between ltn
  exact Cheap.of_block (mt Test.mk_eq_zero.mpr hu) hn (s.cheap lo) hi

omit [SpectrumAPI] in
private theorem eventually_scale {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∃ k : ℕ, 1+k < ε*(n : ℝ) ∧ δ*(n : ℝ) ≤ k * Real.log 2 := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨ε/2 * Real.log 2, by positivity, ?_⟩
  filter_upwards [slack (half_lt_self he) 2] with n hn
  refine ⟨⌈ε/2*n⌉₊, ?_, ?_⟩
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ ε/2*n by positivity)]
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) pos.le

theorem powering : PoweringAPI := by
  constructor
  intro X K _ _ _ _ α _ A full t ht y ny h
  obtain ⟨β, _, B, fullB, u, eq, hint⟩ := integral_test y
  have nu := mt eq.zero_iff.mpr ny
  apply ((Equi.refl _).modular eq).mpr
  apply Relation.modular _ full fullB
  apply SoftRate.relation _ hint
  apply Dynamic.powering ht hint (mt Test.mk_eq_zero.mpr nu)
  intro c hc ε he
  obtain ⟨δ, hδ, e⟩ := eventually_scale he
  obtain ⟨k, freq⟩ := h c hc δ hδ
  refine ⟨k, (freq.and_eventually e).mono ?_⟩
  rintro n ⟨⟨v, err, bit, spec⟩, l, lt, le⟩
  refine ⟨v, err, bit, Cheap.of_spectrum ?_ l lt ?_⟩
  · rw [Test.mk_pow]; exact pow_ne_zero _ nu
  · intro p hp
    exact (spec p hp).trans (add_le_add
      (by rw [Price.eval, Test.mk_pow]
          exact hp.1.toMatrixLaw.of_restricts (eq.pow n).bwd)
      (WithBot.coe_le_coe.mpr le))

end OAI.NumberTheory.Langlands.Tensor.Modular
