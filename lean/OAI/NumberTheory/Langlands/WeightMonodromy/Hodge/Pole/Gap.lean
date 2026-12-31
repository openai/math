module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Extraction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A small width gap beats polynomial factors
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open Filter

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma cutoff_bound (s : Stage) (a : Side) :
    (s.cutoff p a : ℝ) ≤ (p : ℝ) ^ span s a * s.m ^ 32 := by
  cases a
  · simp [Stage.cutoff, Stage.terminal, span]
  · simpa [Stage.cutoff, Stage.center, span] using
      pow_le_pow_right₀ (by exact_mod_cast s.m_pos : (1 : ℝ) ≤ s.m)
        (by decide : 16 ≤ 32)

lemma gap_ratio (K : ℕ) (a : Side) (e : ℝ) (he : 0 < e) :
    ∀ᶠ s in large K, ∀ k : ℕ, span s a + e*s.m ≤ k →
      s.b+1 ≤ σ p s a / pRad p k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let q := (p : ℝ)^e
  have hq : 1 < q := Real.one_lt_rpow hp he
  have h : ∀ᶠ m : ℕ in atTop, (K+1 : ℝ) * m^33 ≤ q^m := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 33 hq).const_mul (K+1 : ℝ)
    rw [mul_zero] at h
    filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with m hm
    rw [← div_le_one (pow_pos (by linarith : 0 < q) m), mul_div_assoc]
    exact hm
  filter_upwards [(large_top K).eventually h, large_b K] with s hm hb k hk
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  rw [σ, pRad_nat, inv_pow, div_inv_eq_mul, ← div_eq_inv_mul,
    le_div_iff₀ (by exact_mod_cast cutoff_pos s a)]
  calc
    _ ≤ ((K+1) * s.m) * ((p : ℝ)^span s a * s.m^32) := by
      rw [hb, Nat.cast_mul]
      exact mul_le_mul (by linarith) (cutoff_bound s a) (by positivity) (by positivity)
    _ = (p : ℝ)^span s a * ((K+1) * s.m^33) := by ring
    _ ≤ (p : ℝ)^span s a * q^s.m := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by
      simpa [q, Real.rpow_add (by linarith : (0 : ℝ) < p),
        Real.rpow_mul (Nat.cast_nonneg p)] using Real.rpow_le_rpow_of_exponent_le hp.le hk

/-- Choose a number of cycles. The extra depth cost is covered by
the pad with any fixed margin. -/
public lemma gap (K : ℕ) (w : Grade) (a : Side) (δ : ℝ) (hδ : 0 < δ) (c : ℝ) :
    ∀ᶠ s in large K, ∃ n : ℕ,
      s.b+1 ≤ σ p s a / pRad p ((w.h*n : ℕ) : ℝ) ∧
      w.d*n + c ≤ w.slope * span s a + pad δ s := by
  have hw : 0 < w.slope+1 := add_pos_of_nonneg_of_pos w.nn zero_lt_one
  let e := δ / (w.slope+1)
  have he : 0 < e := div_pos hδ hw
  have he' : (w.slope+1) * e = δ := mul_div_cancel₀ _ hw.ne'
  have ht := (tendsto_natCast_atTop_atTop.comp (large_top K)).const_mul_atTop he
  filter_upwards [gap_ratio (p := p) K a e he, ht.eventually (eventually_ge_atTop (w.d+c))]
    with s hg hm
  change w.d+c ≤ e*s.m at hm
  let x := span s a + e*s.m
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : (0 : ℝ) < w.h := by exact_mod_cast w.pos
  let n := ⌈x/w.h⌉₊
  have hlo : x ≤ w.h*(n : ℝ) := (div_le_iff₀' hh).mp (Nat.le_ceil _)
  refine ⟨n,hg _ (by rw [Nat.cast_mul]; exact hlo), ?_⟩
  have hn : (n : ℝ) ≤ x/w.h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hnx : w.h*(n : ℝ) ≤ x + w.h := by
    simpa [mul_add, mul_div_cancel₀ _ hh.ne'] using mul_le_mul_of_nonneg_left hn hh.le
  calc
    _ = w.slope * (w.h*n) + c := by rw [← mul_assoc, w.mul_h]
    _ ≤ w.slope * (x+w.h) + c := by gcongr; exact w.nn
    _ ≤ _ := by
      have hl : δ * s.m ≤ pad δ s := Nat.le_ceil _
      nth_rw 1 [← he'] at hl
      rw [mul_add, w.mul_h]
      unfold x
      linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
