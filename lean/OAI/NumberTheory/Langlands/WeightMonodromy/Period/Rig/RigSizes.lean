module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Rig
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ClockBounds

/-!
# Room on the arithmetic clock

The relative scales for sparse incidence apply eventually, provided the
log-root-discriminant charge beyond log-degree is bounded independently
of the tick.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Rig

open Sparse Real Filter

private theorem past (d : ℝ) : ∀ᶠ t : ℕ in atTop, d ≤ (t:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)

/-- Fixed power terms absorbed. -/
private theorem absorb (a b : ℝ) {d : ℝ} (hd : 0 < d) {i j : ℕ} (h : i < j) :
    ∀ᶠ t : ℕ in atTop, a + (t:ℝ)^i * b ≤ (t:ℝ)^j * d := by
  filter_upwards [past 1, past ((max a 0 + b) / d)] with t ht hsize
  calc
    _ ≤ (t:ℝ)^i * max a 0 + (t:ℝ)^i * b :=
        add_le_add ((le_max_left ..).trans
          (le_mul_of_one_le_left (le_max_right ..) (one_le_pow₀ ht))) le_rfl
    _ ≤ _ := by
      rw [← mul_add]
      refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hsize) (by positivity)).trans ?_
      rw [← mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht h) hd.le

variable {c : Challenge} (r : Rig c)

private theorem big {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t in atTop, T t ^ 1024 ≤ r.A t * d := by
  have hp := one_lt_two.trans_le (prime c)
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt (150*1024) hp).eventually
    (gt_mem_nhds hd)] with t ht
  rw [T, ← pow_mul, mul_comm (r.A t)]
  refine ((div_le_iff₀ (pow_pos (zero_lt_one.trans hp) t)).mp ht.le).trans
    (mul_le_mul_of_nonneg_left ?_ hd.le)
  rw [r.A_eq]
  exact pow_le_pow_right₀ hp.le (Nat.le_self_pow (by decide) t)

private theorem eventually_A (a) : ∀ᶠ t in atTop, a ≤ r.A t := by
  filter_upwards [past a, past 1, r.big zero_lt_one] with t ht h1 h
  rw [mul_one] at h
  exact (((ht.trans (tick_le t)).trans (le_self_pow₀ (h1.trans (tick_le t)) (by decide))).trans h)

private theorem reach :
    ∀ᶠ t in atTop, log r.cp.C + (c.P.α : ℝ) * (r.start t + r.span + 1/16) ≤
      (t:ℝ)^70 * log c.P.p := by
  filter_upwards [absorb (log r.cp.C + c.P.α * (r.span + 1/16))
    (100 * log c.P.p * c.P.α) (log_pos (one_lt_two.trans_le (prime c)))
    (by decide : 30 < 70)] with t h
  rw [start, r.A_log]
  exact le_trans (le_of_eq (by ring)) h

private theorem shift : ∀ᶠ t in atTop, r.y t (c.J t) + r.span ≤ T t := by
  obtain ⟨u,v,h⟩ : ∃ u v : ℕ, ∀ t, c.J t = u + t^100 * v := by
    unfold Challenge.J Challenge.late
    cases c.rank
    · exact ⟨c.m+c.j₀+1, c.P.first.k*c.M, fun t => by rw [Bool.cond_false]; ring⟩
    · exact ⟨2*c.m+1, 0, fun t => by rw [Bool.cond_true]; ring⟩
  have hp : (0:ℝ) < 1 / 2 := by norm_num
  filter_upwards [absorb r.span (100 * log c.P.p) hp (by decide : 30 < 150),
    absorb (u * log c.P.Q) (v * log c.P.Q) hp (by decide : 100 < 150)] with t ht ht'
  rw [y, start, r.A_log, h, T]
  push_cast
  linarith

private theorem degree_pow :
    ∀ᶠ t in atTop, (r.K t).d ≤ c.P.p ^ (t ^ 110) := by
  have hp : 2 ≤ c.P.p := (Fact.out (p := c.P.p.Prime)).two_le
  have hD : r.cp.D ≤ c.P.p ^ r.cp.D :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hp _)
  filter_upwards [absorb r.cp.D r.cp.D zero_lt_one (by decide : 101 < 110)] with t h
  refine ((r.cp.degree _).trans (Nat.pow_le_pow_left hD _)).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by omega) ?_
  rw [mul_add, mul_one, add_comm, mul_comm]
  rw [mul_one] at h
  exact_mod_cast h

private theorem log_degree (a : ℝ) : ∀ᶠ t in atTop, a + log (r.K t).d ≤ T t / 2 := by
  filter_upwards [r.degree_pow, absorb a (log c.P.p) (by norm_num : (0:ℝ) < 1/2)
    (by decide : 110 < 150)] with t ht ht'
  rw [mul_one_div] at ht'
  refine (add_le_add le_rfl ?_).trans ht'
  rw [← Nat.cast_pow, ← log_pow]
  exact log_le_log (Nat.cast_pos.mpr (r.K t).d_pos) (by exact_mod_cast ht)

private theorem dvd : ∀ᶠ t in atTop, r.amp t ^ 10 ∣ (r.v t).relE (r.le t) := by
  let e := (r.coarse.ramIdx ℚ).factorization c.P.p
  filter_upwards [absorb e 10 zero_lt_one (by decide : 30 < 101)] with t h
  rw [mul_one] at h
  have h' : e + t^30 * 10 ≤ t^101 := by exact_mod_cast h
  have hp : c.P.p.Prime := Fact.out
  have hr := r.cp.ram (r.v t) (by simp [v])
  have hu := (r.v t).relE_mul (r.le t)
  have he := ((r.v t).relE_pos (r.le t)).ne'
  have hn := (r.coarse.ramIdx_pos ℚ).ne'
  rw [v, GField.below_visible] at hu
  change (r.v t).relE _ * r.coarse.ramIdx ℚ = (r.v t).ramIdx ℚ at hu
  rw [← hu, hp.pow_dvd_iff_le_factorization (mul_ne_zero he hn),
    Nat.factorization_mul he hn, Finsupp.add_apply, add_comm] at hr
  rw [amp, ← pow_mul, hp.pow_dvd_iff_le_factorization he]
  exact Nat.le_of_add_le_add_left (h'.trans hr)

public theorem eventually_ready (d : ℝ)
    (hd : ∀ t, log (NumberField.rootDiscr (r.K t)) ≤ d + log (r.K t).d) :
    ∀ᶠ t in atTop, r.Ready t := by
  have hT (a) : ∀ᶠ t in atTop, a ≤ T t := (past a).mono fun t h => h.trans (tick_le t)
  filter_upwards [past 100, hT (logPrime r.anchor), hT r.bad.card, hT (lowOrder r.base),
    hT r.cells, r.log_degree d, r.log_degree (log c.P.p),
    r.degree_pow, absorb 200 100 zero_lt_one (by decide : 110 < 200),
    c.height_eventually false, c.height_eventually true, r.dvd, r.big zero_lt_one,
    r.big r.rate_pos, r.eventually_A r.rate, r.shift, r.eventually_A (exp r.span), r.reach]
    with t ht ha hb hl hc hcost hcont he he' hf hf' hv hg hw hr hs hs' h
  rw [mul_one] at hg
  refine ⟨ht,ha,hb,hl,hc, ((hd t).trans hcost).trans (half_le_self (by unfold T; positivity)),
    hcont, ⟨_,he,?_⟩, ?_, hv,hg,hw,hr,hs,hs',h⟩
  · rw [Nat.cast_pow]; linarith only [he']
  · rintro (_|_)
    · exact hf.2
    · exact hf'.2

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Rig
