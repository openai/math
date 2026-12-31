module

public import OAI.NumberTheory.Langlands.LFuncBasic
public import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import Mathlib.Analysis.PSeries

/-!
# Bounds on sums over prime powers

We count fibers of the prime-power norm (at most the field degree), then compare
sums with a p-series.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

variable {K : Type} [Field K] [NumberField K]

/-- Norm of a prime power. -/
def primeNormK (p : FinPlace K × ℕ+) : ℕ :=
  p.1.q ^ (p.2 : ℕ)

lemma one_lt_primeNormK (p : FinPlace K × ℕ+) : 1 < primeNormK p :=
  one_lt_pow₀ p.1.one_lt_q p.2.2.ne'

lemma primeTimeK_eq_log (p : FinPlace K × ℕ+) :
    primeTimeK p = Real.log (primeNormK p) := by
  simp [primeNormK, primeTimeK, FinPlace.logNorm, Real.log_pow]

lemma exp_primeTimeK (p : FinPlace K × ℕ+) :
    Real.exp (primeTimeK p) = primeNormK p := by
  rw [primeTimeK_eq_log, Real.exp_log]
  exact_mod_cast (Nat.zero_lt_one.trans (one_lt_primeNormK p))

lemma primeTimeK_pos (p : FinPlace K × ℕ+) : 0 < primeTimeK p :=
  mul_pos (by exact_mod_cast p.2.2) p.1.logNorm_pos

lemma log_two_le_primeTimeK (p : FinPlace K × ℕ+) :
    Real.log 2 ≤ primeTimeK p := by
  rw [primeTimeK_eq_log]
  apply Real.log_le_log (by norm_num)
  exact_mod_cast (show 2 ≤ primeNormK p from one_lt_primeNormK p)

lemma primeNormK_pow (p : FinPlace K × ℕ+) :
    primeNormK p = p.1.p.val ^ (p.1.resDeg * (p.2 : ℕ)) := by
  rw [primeNormK, p.1.q_eq, pow_mul]

lemma prime_eq_of_primeNormK_eq {p r : FinPlace K × ℕ+}
    (h : primeNormK p = primeNormK r) : p.1.p = r.1.p := by
  apply Subtype.ext
  rw [primeNormK_pow, primeNormK_pow] at h
  have hd := dvd_pow_self p.1.p.val (Nat.mul_pos p.1.resDeg_pos p.2.2).ne'
  exact (Nat.prime_dvd_prime_iff_eq p.1.p.property r.1.p.property).mp
    (p.1.p.property.dvd_of_dvd_pow (hd.trans (dvd_of_eq h)))

lemma card_le_of_primeNormK_eq {s : Finset (FinPlace K × ℕ+)} {n : ℕ}
    (h : ∀ p ∈ s, primeNormK p = n) : s.card ≤ Module.finrank ℚ K := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  refine le_trans ?_ (FinPlace.card_placesOver_le K x.1.p)
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (FinPlace.mem_placesOver _ _).mpr (prime_eq_of_primeNormK_eq
      ((h p hp).trans (h x hx).symm))
  · intro p hp r hr he
    have hpr := (h p hp).trans (h r hr).symm
    rw [primeNormK, primeNormK, he] at hpr
    exact Prod.ext he (Subtype.ext (pow_right_strictMono₀ r.1.one_lt_q |>.injective hpr))

variable (K)

lemma finite_fiber_primeNormK (n : ℕ) :
    Set.Finite {p : FinPlace K × ℕ+ | primeNormK p = n} := by
  by_contra hi
  obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hi (Module.finrank ℚ K + 1)
  exact not_lt_of_ge (card_le_of_primeNormK_eq (fun _ hp ↦ hs hp)) (by omega)

lemma tendsto_primeNormK : Tendsto (primeNormK (K := K)) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact .cofinite_of_finite_preimage_singleton (finite_fiber_primeNormK K)

lemma tendsto_primeTimeK : Tendsto (primeTimeK (K := K)) cofinite atTop := by
  rw [show primeTimeK = _ from funext (primeTimeK_eq_log (K := K))]
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_primeNormK K))

lemma sum_comp_primeNormK_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (s : Finset (FinPlace K × ℕ+)) :
    ∑ p ∈ s, f (primeNormK p) ≤
      Module.finrank ℚ K * ∑ n ∈ s.image primeNormK, f n := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ p ∈ s, primeNormK p ∈ s.image primeNormK from
      fun p hp ↦ Finset.mem_image_of_mem _ hp), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h : ∀ p ∈ s.filter (fun p ↦ primeNormK p = n), primeNormK p = n :=
    fun _ hp ↦ (Finset.mem_filter.mp hp).2
  rw [Finset.sum_congr rfl (fun p hp ↦ congrArg f (h p hp)), Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_of_primeNormK_eq h) (hf n)

lemma summable_comp_primeNormK {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun p : FinPlace K × ℕ+ ↦ f (primeNormK p)) := by
  refine summable_norm_iff.mp (summable_of_sum_le
    (c := Module.finrank ℚ K * ∑' n, ‖f n‖) (fun _ ↦ norm_nonneg _) ?_)
  intro s
  exact (sum_comp_primeNormK_le K (fun n ↦ norm_nonneg (f n)) s).trans
    (mul_le_mul_of_nonneg_left (hf.norm.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _))
      (Nat.cast_nonneg _))

lemma summable_primeNormK_rpow {a : ℝ} (ha : a < -1) :
    Summable (fun p : FinPlace K × ℕ+ ↦ (primeNormK p : ℝ) ^ a) :=
  summable_comp_primeNormK K (Real.summable_nat_rpow.mpr ha)

lemma summable_exp_primeTimeK {a : ℝ} (ha : a < -1) :
    Summable (fun p : FinPlace K × ℕ+ ↦ Real.exp (a * primeTimeK p)) := by
  refine (summable_primeNormK_rpow K ha).congr fun p ↦ ?_
  rw [← exp_primeTimeK, ← Real.exp_mul, mul_comm]

variable {K} in
lemma primeTimeK_one (v : FinPlace K) : primeTimeK (v, 1) = v.logNorm := by
  simp [primeTimeK]

lemma FinPlace.summable_q_rpow {a : ℝ} (ha : a < -1) :
    Summable (fun v : FinPlace K ↦ (v.q : ℝ) ^ a) := by
  have hi : Function.Injective (fun v : FinPlace K ↦ (v, (1 : ℕ+))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  simpa [Function.comp_def, primeNormK] using (summable_primeNormK_rpow K ha).comp_injective hi

lemma summable_rpow_exp_primeTimeK {a : ℝ} (ha : a < -1) (b : ℝ) :
    Summable (fun p : FinPlace K × ℕ+ ↦ primeTimeK p ^ b * Real.exp (a * primeTimeK p)) := by
  obtain ⟨c, hac, hc⟩ := exists_between ha
  refine (summable_exp_primeTimeK K hc).of_norm_bounded_eventually ?_
  filter_upwards [(tendsto_primeTimeK K).eventually
    ((isLittleO_rpow_exp_pos_mul_atTop b (sub_pos.mpr hac)).bound zero_lt_one)] with p hp
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, sub_mul, Real.exp_sub] at hp
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (le_div_iff₀ (Real.exp_pos _)).mp hp

end OAI.NumberTheory.Langlands
