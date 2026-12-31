module

public import OAI.NumberTheory.Langlands.Tensor.ModularAPI.ModularAPI
public import OAI.NumberTheory.Langlands.Tensor.Modular.Criterion
public import OAI.NumberTheory.Langlands.Tensor.Trace
public import OAI.NumberTheory.Langlands.Tensor.Modular.Packing

/-!
# Semiring arguments for modular comparison

Dynamic powering has been packaged into the ordinary-proxy criterion.
Now all arguments here can work on the semiring of tests instead of
constructing gates.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

open Filter

variable {X Y K : Type} [Field K] [NumberField K]

private theorem map_pow_fmt {α : Type} (A : Format X α) (f : X → Y) (n : ℕ) :
    (A.pow n).map f = (A.map f).pow n := by
  ext
  simp only [Format.map_eqAt, Format.pow_eqAt]
  exact ⟨fun h i x e => h x e i, fun h x e i => h i x e⟩

private theorem map_legs_full [Finite X] {α : X → Type} (f : X → Y) :
    ((Format.legs (α := α) id).map f).IsFull := by
  convert Format.isFull_legs (α := α) f
  ext
  simp

theorem simulation : Comparisons.Simulation (Modular (K := K)) := by
  intro X Y _ _ _ _ f _ x y h z simulate
  induction x using Test.ind_legs with
  | h t =>
    rw [Test.relabel_mk] at h
    apply ProxyRate.modular
    apply transfer_proxy h (map_legs_full _) (Format.isFull_legs _)
    intro n v hv
    apply simulate
    rwa [Test.relabel_mk, map_pow_fmt]

theorem saturated : Comparisons.Saturated (Modular (K := K)) := by
  intro X _ _ x y ny h
  apply of_frequent_proxy ny
  intro c hc ε hε
  obtain ⟨n, m, hn, hm, budget, mod⟩ := h (ε/2 * Real.log 2)
    (mul_pos (by positivity) (Real.log_pos (by norm_num)))
  have size : (m : ℝ) ≤ (2 : ℝ)^(ε/2*n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by norm_num)]
    exact budget.trans (le_of_eq (by ring))
  obtain ⟨b, hb, e⟩ := proxy mod (c*n) (by positivity) (ε/2*n) (by positivity)
  refine ⟨b, frequently_atTop.mpr ?_⟩
  intro a
  obtain ⟨k, hk, ka⟩ := (e.and (eventually_ge_atTop a)).exists
  refine ⟨n*k, ka.trans (Nat.le_mul_of_pos_left k hn), ?_⟩
  rw [pow_mul, pow_mul, Nat.cast_mul]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (hk.pay ((Saved.cast m size).pow k)).mono
  · linarith
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) this) hb
  · exact le_of_eq (by ring)

variable [Finite X] [Nonempty X] {x y : Test X K}

theorem relabel [SpectrumAPI] [Finite Y] [Nonempty Y]
    (h : Modular x y) (f : X → Y) : Modular (Test.relabel f x) (Test.relabel f y) := by
  induction x using Test.ind_legs with
  | h t =>
    rw [Test.relabel_mk]
    apply ProxyRate.modular
    apply transfer_proxy h (Format.isFull_legs _) (map_legs_full _)
    intro n v hv
    rw [← map_pow_fmt, ← Test.relabel_mk, ← map_pow]
    exact SpectrumAPI.ordinary_rules.relabel hv _

theorem mul (h : Modular x y) (z : Test X K) : Modular (x*z) (y*z) := by
  obtain ⟨α, _, A, _, t, eq, hint⟩ := integral_test z
  apply (((Equi.refl _).mul eq).modular ((Equi.refl _).mul eq)).mpr
  obtain ⟨b, hb, bit⟩ := exists_bits t hint
  apply ProxyRate.modular
  intro c hc ε he
  obtain ⟨r, hr, e⟩ := proxy h (c+b) (by positivity) ε he
  refine ⟨r+b, by positivity, ?_⟩
  filter_upwards [e] with n hn
  rw [mul_pow, mul_pow, ← Test.mk_pow, add_mul]
  exact (hn.times (A.pow n) (bits_tpow bit n)).mono (le_of_eq (by ring)) le_rfl le_rfl

/-- For an integral demand we can uniformly handle all block counts
from zero through n while achieving accuracies and costs per n.
Small block counts: exact tensor as proxy and pay trivial ordinary rank. -/
private theorem uniform {α} [Finite α] {A : Format X α} {t : α → K}
    (hint : ∀ i, IsIntegral ℤ (t i)) (h : Modular (Test.mk A t) y)
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ n : ℕ in atTop, ∀ i ≤ n,
      Proxy (Test.mk A t ^ i) (y^i) (-c*n) (b*n) (ε*n) := by
  obtain ⟨r, hr, saved⟩ : ∃ r, 0 ≤ r ∧ Saved (Test.mk A t) y r := by
    by_cases hy : y = 0
    · subst y
      rw [of_right_zero h]
      exact ⟨0, le_rfl, .refl _⟩
    exact saved_any _ hy
  obtain ⟨M, hM, room⟩ : ∃ M : ℝ, 0 < M ∧ r ≤ ε*M :=
    ⟨r/ε+1, by positivity, by rw [mul_add, mul_div_cancel₀ _ he.ne']; linarith⟩
  obtain ⟨b, hb, bit⟩ := exists_bits t hint
  obtain ⟨q, hq, e⟩ := proxy h (c*M) (by positivity) ε he
  obtain ⟨a, ha⟩ := eventually_atTop.mp e
  refine ⟨max b q, hb.trans (le_max_left _ _), ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (M*a))] with n hn
  change M*a ≤ n at hn
  intro i hi
  have le : (i : ℝ) ≤ n := by exact_mod_cast hi
  have pay {p} (hle : p ≤ max b q) : p*i ≤ max b q * n :=
    mul_le_mul hle le (by positivity) (hb.trans (le_max_left ..))
  rcases le_total (M*i) (n : ℝ) with small|big
  · rw [← Test.mk_pow]
    apply Proxy.exact_proxy (fun j => (bits_tpow bit i j).mono (pay (le_max_left ..)))
    rw [Test.mk_pow]
    apply (saved.pow i).mono
    calc r*i ≤ ε*M*i := mul_le_mul_of_nonneg_right room (by positivity)
         _ ≤ ε*n := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left small he.le
  · have ai : a ≤ i := by exact_mod_cast le_of_mul_le_mul_left (hn.trans big) hM
    apply (ha i ai).mono _ (pay (le_max_right ..)) (mul_le_mul_of_nonneg_left le he.le)
    linarith [mul_le_mul_of_nonneg_left big hc.le]

variable [SpectrumAPI]

theorem add (h : Modular x y) (z : Test X K) : Modular (x+z) (y+z) := by
  obtain ⟨α, _, A, _, t, eqx, ht⟩ := integral_test x
  obtain ⟨β, _, B, _, u, eqz, hu⟩ := integral_test z
  obtain ⟨b, hb, bit⟩ := exists_bits u hu
  apply ((eqx.add eqz).modular ((Equi.refl _).add eqz)).mpr
  apply ProxyRate.modular
  intro c hc ε he
  have hx := (eqx.modular (.refl _)).mp h
  obtain ⟨q, hq, e⟩ := uniform ht hx (show 0 < c+b by positivity) he
  refine ⟨q+b, by positivity, ?_⟩
  filter_upwards [e] with n hn
  apply Proxy.binomial
  intro i hi
  rw [← Test.mk_pow B]
  have le : b*((n-i : ℕ) : ℝ) ≤ b*n :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) hb
  exact ((hn i hi).times (B.pow _) (bits_tpow bit (n-i))).mono
    (by linarith) (by linarith) le_rfl

theorem rules : Comparisons.Rules (Modular (K := K)) where
  of_restricts := of_restricts
  trans := trans
  add := add
  mul := mul
  relabel := relabel

theorem api : ModularAPI where
  rules := rules
  saturated := saturated
  simulation := simulation
  reflect := reflect
  rational := rational

end OAI.NumberTheory.Langlands.Tensor.Modular
