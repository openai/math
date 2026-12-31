module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Drizzle
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Expense
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Dot
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Grid
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Depths

* Taps: the default observations for squares.
* Stake: all the degree at the anchor place only.
* Tank: stake plus taps. Used as the high boost during propagation.

Their affordability; also convenient helpers for using the Meter
after adding depths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real

variable {V A G L : Type}

namespace Route

open Classical in
def stake (P : Route V L) (a : V) : V → ℝ :=
  Pi.single a (P.d / P.n a)

def tank (P : Route V L) (a : V) : V → ℝ :=
  P.stake a + P.taps

variable {P : Route V L}

lemma stake_at (a) : P.stake a a = P.d / P.n a := by simp [stake]

lemma stake_away {v a} (h : v ≠ a) : P.stake a v = 0 := by simp [stake, h]

lemma Good.stake_nonneg (hp : P.Good) (a) : 0 ≤ P.stake a := by
  intro v
  rcases eq_or_ne v a with rfl | h
  · rw [stake_at]
    exact div_nonneg hp.d_pos.le (hp.npos _).le
  · exact (stake_away h).ge


lemma taps_active {v} (h : v ∈ P.active) : P.taps v = exp (6 * P.R) := by simp [taps, h]

lemma taps_away {v} (h : v ∉ P.active) : P.taps v = 0 := by simp [taps, h]

lemma taps_nonneg (P : Route V L) : 0 ≤ P.taps := by
  intro v; rw [taps, Pi.zero_apply]; split <;> positivity

lemma stake_le (P : Route V L) (a) : P.stake a ≤ P.tank a :=
  le_add_of_nonneg_right P.taps_nonneg

lemma Good.taps_le (hp : P.Good) (a) : P.taps ≤ P.tank a :=
  le_add_of_nonneg_left (hp.stake_nonneg _)

lemma tank_pos {v a} (h : 0 < P.tank a v) : v = a ∨ v ∈ P.active := by
  by_contra! hn
  rw [tank, Pi.add_apply, stake_away hn.1, taps_away hn.2] at h
  simp at h

variable [Fintype V]

lemma Ranged.logP_min (hp : P.Ranged) {v} (hv : v ∈ P.active) :
    1 / 10 ≤ P.logP v := by
  obtain ⟨n, hn⟩ := hp.logP_integer _ hv
  have h1 : (1 : ℝ) < n := by
    rw [← hn]
    simpa using exp_lt_exp.mpr (hp.logP_pos v hv)
  have h2 : 2 ≤ n := (show 1 < n by exact_mod_cast h1)
  growth [hn, (show (2 : ℝ) ≤ n by exact_mod_cast h2)]

lemma Ranged.reach (hp : P.Ranged) {U : Side L} (hu : P.High U) {s : ℝ} (hs : s ≤ P.R)
    {v} (hv : v ∈ P.active) :
    U.highOrd P.H * exp s * P.logP v ≤ P.taps v := by
  rw [taps_active hv]
  growth [hu.ord_max hp.toValid, hp.logP_pos v hv, hp.logP_le v hv, hs, hp.twice, hp.one]


lemma Ranged.cover_taps (hp : P.Ranged) {U Q : Side L} (hu : P.High U) (hq : Q.I.hi ≤ P.R)
    {t} (ht : P.taps ≤ t) :
    P.Covers Q U t := by
  intro v hv
  rw [← mul_assoc]
  apply le_trans _ (ht v)
  simpa only [mul_one] using mul_le_mul (hp.reach hu hq hv)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (hp.logP_pos v hv).le))
    (exp_pos _).le (P.taps_nonneg v)

open Finset Classical in
lemma Ranged.total (hp : P.Ranged) :
    ∑ v ∈ univ.filter (· ∈ P.active), P.n v ≤ exp (3 * P.R) := by
  have hm : ∀ v ∈ univ.filter (· ∈ P.active), P.logP v ∈ logs P.R :=
    fun v h => mem_logs (hp.logP_integer _ (mem_filter.mp h).2)
      (hp.logP_le _ (mem_filter.mp h).2)
  rw [← sum_fiberwise_of_maps_to hm]
  simp_rw [filter_filter]
  apply le_trans (sum_le_sum (fun s _ => hp.sum_le s))
  simpa using (count_logs hp.one).le

end Route

variable [Fintype V] {W : World V A G}

lemma Affordable.of_le {R t s} (ht : Affordable W R t)
    (hn : ∀ v, 0 < W.n v) (hs : 0 ≤ s) (hst : s ≤ t) :
    Affordable W R s :=
  ⟨hs, (W.dot_mono hn hst).trans ht.cost⟩

namespace Stage

variable [Fintype A] {C : Ac} [Abel C] [Measured C]
variable {D : Diagram C V A G} {lab : G → L} {P : Route V L} {anchor : V}
variable (h : Stage D W lab P anchor)
include h

lemma pos (v) : 0 < W.n v := by rw [← h.weights]; exact h.npos v

lemma dot_stake : W.dot (P.stake anchor) = P.d := by
  classical
  rw [Route.stake, W.dot_single, ← h.weights, mul_div_cancel₀ _ (h.npos _).ne']

lemma dot_taps : W.dot P.taps ≤ exp (9 * P.R) := by
  classical
  simp only [World.dot, Route.taps, ← h.weights, mul_ite, mul_zero,
    ← Finset.sum_filter, ← Finset.sum_mul]
  rw [show 9 * P.R = 3 * P.R + 6 * P.R by ring, exp_add]
  exact mul_le_mul_of_nonneg_right h.total (exp_pos _).le

lemma tank : Affordable W P.R (P.tank anchor) := by
  refine ⟨P.taps_nonneg.trans (h.taps_le _), ?_⟩
  rw [Route.tank, W.dot_add, h.dot_stake]
  growth [h.d_max, h.dot_taps, h.one]

lemma stake : Affordable W P.R (P.stake anchor) :=
  h.tank.of_le h.pos (h.stake_nonneg _) (P.stake_le _)

lemma taps : Affordable W P.R P.taps :=
  h.tank.of_le h.pos P.taps_nonneg (h.taps_le _)


lemma range {v} (hv : 0 < P.tank anchor v) :
    v ∈ W.ordinary ∧ 1 / 10 ≤ W.L v ∧ W.L v ≤ 2 * P.R := by
  rcases Route.tank_pos hv with rfl | hv
  · exact ⟨h.anchor_ord, (by norm_num : (1:ℝ)/10 ≤ 1).trans h.anchor_min,
      h.anchor_max.trans (by linarith only [h.one])⟩
  · rw [← h.logs _ hv]
    exact ⟨h.ordinary hv, h.logP_min hv, h.logP_le _ hv⟩

end Stage

/-- Depths usable with the Meter, with extra room compared with
`Affordable`. -/
structure Paid (W : World V A G) (R : ℝ) (t : V → ℝ) : Prop where
  nonneg : 0 ≤ t
  cost : W.dot t ≤ exp (1000 * R)

namespace Affordable

variable {R : ℝ} {t u v s : V → ℝ}

lemma paid (ht : Affordable W R t) (h : 1 ≤ R) : Paid W R t :=
  ⟨ht.nonneg, ht.cost.trans (exp_le_exp.mpr (by linarith only [h]))⟩

lemma zero (W : World V A G) (R) : Affordable W R 0 :=
  ⟨le_rfl, by rw [W.dot_zero]; exact (exp_pos _).le⟩

lemma quadruple (ht : Affordable W R t) (hu : Affordable W R u)
    (hv : Affordable W R v) (hs : Affordable W R s)
    (h : 1 ≤ R) : Paid W R (t + u + v + s) where
  nonneg := add_nonneg (add_nonneg (add_nonneg ht.nonneg hu.nonneg) hv.nonneg) hs.nonneg

  cost := by
    rw [W.dot_add, W.dot_add, W.dot_add]
    have h4 : 4 * exp (100 * R) ≤ exp (1000 * R) := by growth [h]
    linarith only [h4, ht.cost, hu.cost, hv.cost, hs.cost]

lemma triple (ht : Affordable W R t) (hu : Affordable W R u)
    (hv : Affordable W R v) (h : 1 ≤ R) : Paid W R (t + u + v) := by
  simpa only [add_zero] using quadruple ht hu hv (zero W R) h

lemma degree_cap (ht : Affordable W R t) (h : 1 ≤ R)
    {a} (ha : W.degree a ≤ exp R) :
    W.degree (a-t) ≤ exp (1000 * R) := by
  rw [W.degree_sub]
  growth [ha, h, ht.cost]

end Affordable

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

/-!
# Simplified rank bounds

Fees we can pay throughout:
* `price`, for low sides; also for the whole propagation.
* `localFee`, for high sides. A finer scale needed for the
  propagation step-by-step; the smaller the width of a
  propagation step might have to be, the cheaper the fee.
  The step fee can in fact be a polynomial factor larger.

We derive rank upper estimates from the Meter:
* Low: rank of any subset ≤ mass of subset plus price.
  If degree boosted, add boost times breadth.
* High: rank of any subset ≤ breadth times degree plus localFee.
  This works even at increased width or partial order.
* Low with tiny RR and soft condition: rank of any subset ≤
  mass plus price even after degree doubled (but not with larger boosts).
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real

variable {L : Type}

namespace Scale

/-- The standard fee. -/
def price (s : Scale) : ℝ := s.R ^ 40 * s.τ * s.vol

/-- Fee scale at a high side. -/
def localFee (s : Scale) (U : Side L) : ℝ :=
  s.R ^ 30 * (U.highOrd s.H)^2 * exp U.I.hi

/-- Widened width at a high side. -/
def wide (s : Scale) (U : Side L) : ℝ :=
  U.highOrd s.H * (2 * s.R)

variable {s : Scale}

lemma Valid.price_pos (h : s.Valid) : 0 < s.price :=
  mul_pos (mul_pos (pow_pos h.R_pos _) h.τ_pos) h.vol_pos

lemma Valid.price_rain (h : s.Valid) :
    s.R ^ 24 * s.τ * s.vol ≤ s.price :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one (by decide)) h.τ_pos.le) h.vol_pos.le

lemma Valid.price_final (h : s.Valid) :
    10000 * s.price ≤ s.ε * s.vol := by
  growth unfold [price, ε] [h.large_1000, h.τ_pos, h.vol_pos]

variable {Q U : Side L}

lemma Valid.localFee_nonneg (h : s.Valid) (U : Side L) : 0 ≤ s.localFee U := by
  have := h.R_pos
  unfold localFee
  positivity

lemma High.localFee_le (g : s.High U) (h : s.Valid) : s.localFee U ≤ s.price := by
  unfold localFee price
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ h.one (by decide)) g.fit
    (by positivity) (pow_nonneg h.R_pos.le _)

lemma High.wide_le (g : s.High U) (h : s.Valid) : s.wide U ≤ exp (1000 * s.R) := by
  growth unfold [wide] [g.ord_max h, h.one]

variable [Finite L]

lemma High.le_wide (g : s.High U) (h : s.Valid) : s.H ≤ s.wide U := by
  conv_lhs => rw [← g.highOrd_mul_horiz s.H]
  exact mul_le_mul_of_nonneg_left g.horiz (g.highOrd_pos h.H_pos).le

lemma Soft.ord_min (g : s.Soft Q) (h : s.Valid) : exp (-2 * s.R) ≤ Q.lowOrd s.d := by
  growth [g.lowOrd_mul_vert s.d, g.vert_pos, g.vert_lt_exp_hi, g.hi, h.d_min]

lemma Soft.vert_min (g : s.Soft Q) (h : s.Valid) : exp (-2 * s.R) ≤ Q.vert := by
  growth [g.lowOrd_mul_vert s.d, g.vert_pos, g.ord, h.H_pos, h.H_max,
    h.τ_tiny, h.τ_pos, h.d_min]

lemma Soft.horiz (g : s.Soft Q) : Q.horiz ≤ 2 * s.R := by
  refine g.horiz_le.trans ?_
  rw [Seg.span]
  linarith only [g.lo, g.hi]

private lemma Soft.max_ord (g : s.Soft Q) (h : s.Valid) :
    max (Q.lowOrd s.d) (exp (-100 * s.R)) = Q.lowOrd s.d :=
  max_eq_left ((exp_le_exp.mpr (by linarith only [h.one])).trans (g.ord_min h))

private lemma Soft.span_fee (g : s.Soft Q) (h : s.Valid)
    (hρ : 1 / s.R ≤ Q.density) :
    exp Q.I.hi * (exp (-100 * s.R) + Q.I.span) ≤ s.R^3 * Q.vert := by
  have hlo : exp Q.I.hi * Q.I.span ≤ s.R ^ 2 * Q.vert := by
    growth unfold [Side.vert, Seg.span]
      [g.span, g.pos.cost_lower, g.pos.span_pos, h.one, hρ]
  rw [mul_add]
  growth [hlo, g.vert_min h, g.hi, h.large_1000]

private lemma Soft.tiny_fee (g : s.Soft Q) (h : s.Valid)
    (hρ : 1 / s.R ≤ Q.density) {d'} (hd : d' ≤ 2 * s.d) :
    Meter.tiny s.R d' (Q.lowOrd s.d) Q.I ≤ s.R ^ 32 * s.τ * s.vol := by
  rw [Meter.tiny, Meter.normal, g.max_ord h, mul_assoc _ (exp _)]
  have hr := mul_nonneg (pow_nonneg h.R_pos.le 25) (sq_nonneg (Q.lowOrd s.d))
  refine (add_le_add (mul_le_mul_of_nonneg_left (g.span_fee h hρ) hr) le_rfl).trans ?_
  growth unfold [vol] [g.vert_pos, g.lowOrd_mul_vert s.d, g.ord,
    h.large_1000, h.d_pos, h.H_pos, h.τ_pos, hd]

private lemma Low.normal_fee (g : s.Low Q) (h : s.Valid) (d') :
    Meter.normal s.R d' (Q.lowOrd s.d) Q.I ≤ s.R ^ 32 * s.τ * s.vol := by
  rw [Meter.normal, (g.soft h).max_ord h, mul_assoc, mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ h.one (by decide)) g.fit
    (by positivity) (pow_nonneg h.R_pos.le _)

private lemma Soft.repay (g : s.Soft Q) (h : s.Valid) :
    2 * s.d * (Q.lowOrd s.d * Q.horiz) + s.R ^ 32 * s.τ * s.vol ≤ s.price := by
  growth unfold [price, vol] [g.horiz, g.ord, g.horiz_pos,
    h.large_1000, h.d_pos, h.H_pos, h.τ_pos]

private lemma High.repay (g : s.High U) (h : s.Valid)
    {j} (hj : 0 ≤ j) (hj' : j ≤ U.highOrd s.H) (d') :
    s.wide U * (j * U.vert) + Meter.normal s.R d' j U.I ≤ s.localFee U := by
  rw [← add_halves (s.localFee _)]
  apply add_le_add
  · growth unfold [localFee, wide]
      [h.large_1000, g.highOrd_pos h.H_pos, hj, hj', g.vert_pos, g.vert_lt_exp_hi]
  · growth unfold [localFee, Meter.normal] [h.large_1000, g.ord_min h, hj, hj']

lemma Valid.cap_H (h : s.Valid) : s.H ≤ exp (1000 * s.R) :=
  h.H_max.trans (exp_le_exp.mpr (by linarith only [h.one]))

lemma Valid.cap_d (h : s.Valid) : 2 * s.d ≤ exp (1000 * s.R) := by
  growth [h.d_max, h.one]

end Scale

variable {V A G ι : Type} [Fintype V] [Fintype A]
variable {C : Ac} [Abel C] [Measured C]
variable {D : Diagram C V A G} {W : World V A G} {lab : G → L}

namespace Meter

lemma upper {R} (m : Meter D W lab R normal) (hR : 1 ≤ R) : Upper D W lab R := by
  intro x hx hx' a ha ha' t ht w hw _ ι _ Q g lo hi q S
  have e : exp (100 * R) ≤ exp (1000 * R) := by gcongr; all_goals linarith only [hR]
  refine (m hx (hx'.trans e) ha (ha'.trans e) hw (q.neat g lo hi)
    ht.nonneg (ht.cost.trans e) S).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, normal]
  gcongr
  norm_num

variable [Fintype ι] [Finite L] {s : Scale} {Q U : Meshed L ι}
variable {x : A → ℝ} {a t : V → ℝ}

private lemma pay_low {f} (m : Meter D W lab s.R f)
    (h : s.Valid) (g : s.Soft Q.toSide) (q : Q.Neat s.R)
    (hx : width x = s.H)
    (ha : 0 ≤ W.degree a) (ha' : W.degree a ≤ exp (1000 * s.R))
    {b} (hb : W.degree a ≤ 2 * s.d + b)
    (hf : f s.R (W.degree a) (Q.lowOrd s.d) Q.I ≤ s.R ^ 32 * s.τ * s.vol)
    (ht : Paid W s.R t)
    (S : Finset Q.Vert) :

    rk (S.sup (vertex D W x a lab (Q.lowOrd s.d) Q t)) ≤
      ∑ i ∈ S, (Q.lowMass s.vol i + Q.breadth (Q.lowOrd s.d) i * b) + s.price := by
  have hw := (g.lowOrd_pos h.d_pos).le
  refine (m (hx.ge.trans' h.H_pos.le) (hx.le.trans h.cap_H) ha ha' hw q
    ht.nonneg ht.cost S).trans ?_
  have hone := mul_le_mul_of_nonneg_right hb
    (Finset.sum_nonneg (s := S) (fun i _ => q.breadth_nonneg hw i))
  have htwo := mul_le_mul_of_nonneg_left (q.sum_breadth_le hw S)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.d_pos.le)
  rw [hx, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum (a := W.degree a), ← Finset.sum_mul]
  simp_rw [q.good.lowMass_eq]
  linarith only [hone, htwo, hf, g.repay h]


lemma low_boost (m : Meter D W lab s.R normal)
    (h : s.Valid) (g : s.Low Q.toSide) (q : Q.Neat s.R)
    (hx : width x = s.H)
    (ha : 0 ≤ W.degree a) (ha' : W.degree a ≤ exp (1000 * s.R))
    {b} (hb : W.degree a ≤ s.d + b)
    (ht : Paid W s.R t) (S : Finset Q.Vert) :
    rk (S.sup (vertex D W x a lab (Q.lowOrd s.d) Q t)) ≤
      ∑ i ∈ S, (Q.lowMass s.vol i + Q.breadth (Q.lowOrd s.d) i * b) + s.price :=
  m.pay_low h (g.soft h) q hx ha ha'
    (by linarith only [h.d_pos, hb]) (g.normal_fee h _) ht S

lemma low (m : Meter D W lab s.R normal)
    (h : s.Valid) (g : s.Low Q.toSide) (q : Q.Neat s.R)
    (hx : width x = s.H) (ha : W.degree a = s.d)
    (ht : Paid W s.R t) (S : Finset Q.Vert) :
    rk (S.sup (vertex D W x a lab (Q.lowOrd s.d) Q t)) ≤
      ∑ i ∈ S, Q.lowMass s.vol i + s.price := by
  simpa only [mul_zero, add_zero] using m.low_boost h g q hx
    (h.d_pos.le.trans ha.ge) (by linarith only [ha, h.cap_d, h.d_pos])
    (b := 0) (by rw [ha, add_zero]) ht S

lemma tiny_low (m : Meter D W lab s.R tiny)
    (h : s.Valid) (g : s.Soft Q.toSide) (q : Q.Neat s.R)
    (hρ : 1 / s.R ≤ Q.density)
    (hx : width x = s.H)

    (ha : 0 ≤ W.degree a) (ha' : W.degree a ≤ 2 * s.d)
    (ht : Paid W s.R t) (S : Finset Q.Vert) :
    rk (S.sup (vertex D W x a lab (Q.lowOrd s.d) Q t)) ≤
      ∑ i ∈ S, Q.lowMass s.vol i + s.price := by
  simpa only [mul_zero, add_zero] using m.pay_low h g q hx ha (ha'.trans h.cap_d)
    (b := 0) (by rwa [add_zero]) (g.tiny_fee h hρ ha') ht S

lemma high_est (m : Meter D W lab s.R normal)
    (h : s.Valid) (g : s.High U.toSide) (q : U.Neat s.R)
    (hx : 0 ≤ width x) (hx' : width x ≤ s.wide U.toSide)
    (ha : 0 ≤ W.degree a) (ha' : W.degree a ≤ exp (1000 * s.R))
    (ht : Paid W s.R t) {j} (hj : 0 ≤ j) (hj' : j ≤ U.highOrd s.H)
    (S : Finset U.Vert) :
    rk (S.sup (vertex D W x a lab j U t)) ≤
      ∑ i ∈ S, W.degree a * U.breadth j i + s.localFee U.toSide := by
  refine (m hx (hx'.trans (g.wide_le h)) ha ha' hj q ht.nonneg ht.cost S).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_comm (width x * _), add_assoc]
  refine add_le_add le_rfl (le_trans (add_le_add ?_ le_rfl) (g.repay h hj hj' _))
  exact mul_le_mul hx' (q.sum_cost_le hj S)
    (Finset.sum_nonneg fun i _ => q.cost_nonneg hj i) (hx.trans hx')


private lemma high_price (m : Meter D W lab s.R normal)
    (h : s.Valid) (g : s.High U.toSide) (q : U.Neat s.R)
    (hx : width x = s.H) (ha : W.degree a = s.d)
    (ht : Affordable W s.R t)
    {j} (hj : 0 ≤ j) (hj' : j ≤ U.highOrd s.H) (S : Finset U.Vert) :
    rk (S.sup (vertex D W x a lab j U t)) ≤
      ∑ i ∈ S, s.d * U.breadth j i + s.price := by
  have r := m.high_est h g q (h.H_pos.le.trans hx.ge) (hx.le.trans (g.le_wide h))
    (h.d_pos.le.trans ha.ge) (by linarith only [ha, h.cap_d, h.d_pos])
    (ht.paid h.one) hj hj' S
  rw [ha] at r
  exact r.trans (add_le_add le_rfl (g.localFee_le h))

lemma high (m : Meter D W lab s.R normal)
    (h : s.Valid) (g : s.High U.toSide) (q : U.Neat s.R)
    (hx : width x = s.H) (ha : W.degree a = s.d)
    (ht : Affordable W s.R t) (S : Finset U.Vert) :
    rk (S.sup (vertex D W x a lab (U.highOrd s.H) U t)) ≤
      ∑ i ∈ S, U.highMass s.vol i + s.price := by
  simp_rw [q.good.highMass_eq]
  exact m.high_price h g q hx ha ht (g.highOrd_pos h.H_pos).le le_rfl S


lemma age (m : Meter D W lab s.R normal)
    (h : s.Valid) (g : s.High U.toSide) (q : U.Neat s.R)
    (hx : width x = s.H) (ha : W.degree a = s.d)
    (ht : Affordable W s.R t) {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    rk (Finset.univ.sup (vertex D W x a lab (r * U.highOrd s.H) U t)) ≤
      r * s.vol + s.price := by
  have hu := (g.highOrd_pos h.H_pos).le
  have e := m.high_price h g q hx ha ht (mul_nonneg hr.1 hu)
    (mul_le_of_le_one_left hu hr.2) Finset.univ
  rw [← Finset.mul_sum, q.sum_breadth, mul_assoc, g.highOrd_mul_horiz] at e
  rw [Scale.vol, ← mul_assoc, mul_comm _ s.d]
  exact e

end Meter

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
