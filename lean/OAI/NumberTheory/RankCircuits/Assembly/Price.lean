module

public import OAI.NumberTheory.RankCircuits.Assembly.Paint

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology


open MeasureTheory

lemma Recipe.fee_pos (d : Recipe) : 0 < d.fee := by
  unfold fee; split <;> cash [d.jitter]

namespace Strip

variable (q : Strip) (d : Recipe)

/-- Slot quantities with tangent scale factored out. -/
def invWidth := q.s⁻¹ - (exp (q.x+q.ℓ))⁻¹
def vol := q.amp * q.ℓ
def hor := q.amp * q.invWidth
def blemish := q.amp * q.hor * log (2/q.ℓ)

/-- Sweep coefficients. -/
def α := √q.s / (8 * q.b)
def buy := q.m * q.s * q.ℓ
def store := q.b / √q.s

/-- SK-compatible loss allowance factors. -/
def premium := d.N * q.amp / q.s * q.taxLog d
def loss := q.store * (q.premium d + (q.b/d.N + q.tail + √d.η) / √q.s)


lemma invWidth_bounds : 0 < q.invWidth ∧ q.invWidth ≤ q.ℓ / q.s := by
  rw [invWidth,exp_add, ← s,mul_inv,←exp_neg q.ℓ,div_eq_mul_inv]
  have hs := inv_pos.mpr q.s_pos
  exact ⟨by linear_combination q.s⁻¹ *
    (exp_lt_one_iff.mpr (neg_neg_of_pos q.pos)),
    by linear_combination q.s⁻¹ * (add_one_le_exp (-q.ℓ))⟩

lemma log_pos : 0 < log (2/q.ℓ) := Real.log_pos (by cash [q.short,q.pos])

lemma tax_ge : log (2/q.ℓ) ≤ q.taxLog d :=
  log_le_log (by cash [q.pos]) (by cash [d.casts,d.small,d.jitter,q.pos])

lemma tax_pos : 0 < q.taxLog d := q.log_pos.trans_le (q.tax_ge d)

lemma tail_pos : 0 < q.tail := by cash [q.clip] unfold [tail]

lemma premium_pos : 0 < q.premium d := by
  cash [d.casts,q.amp_pos,q.tax_pos d,q.s_pos] unfold [premium]
lemma buy_pos : 0 < q.buy := by cash [q.weight,q.s_pos,q.pos] unfold [buy]
lemma vol_pos : 0 < q.vol := mul_pos q.amp_pos q.pos
lemma hor_pos : 0 < q.hor := mul_pos q.amp_pos q.invWidth_bounds.1
lemma blemish_pos : 0 < q.blemish := mul_pos (mul_pos q.amp_pos q.hor_pos) q.log_pos
lemma α_pos : 0 < q.α := by cash [q.s_pos,q.bank_one] unfold [α]
lemma store_pos : 0 < q.store := by cash [q.s_pos,q.bank_one] unfold [store]
lemma loss_pos : 0 < q.loss d := by
  cash [d.casts,q.premium_pos d,q.store_pos,q.bank_one,q.s_pos,q.tail_pos] unfold [loss]


lemma scale : q.store = d.N * q.D d := by
  cash [q.s_pos,d.casts] unfold [store,D,δ]

lemma α_eq : q.α = (1/4)/(2*q.store) := by
  cash [q.bank_one,q.s_pos] unfold [α,store]

lemma amp_α : q.α * q.amp = q.m * q.s := by
  have hp := q.s_pos
  have : 0 < q.b := by cash [q.bank_one]
  unfold α amp
  field_simp; rw [sq_sqrt hp.le]; ring

lemma vol_α : q.α * q.vol = q.buy := by rw [vol, ←mul_assoc, amp_α,buy]

lemma loss_expand : q.buy * q.loss d = 8 * (d.N * q.diag d) + q.lin d := by
  have hp := q.s_pos
  have lhs : q.buy * q.store = q.ℓ * q.m * q.b * √q.s := by
    unfold buy store
    field_simp; rw [sq_sqrt hp.le]; ring
  rw [loss, ←mul_assoc,lhs,mul_add]
  congr 1
  · unfold premium amp diag
    field_simp; rw [sq_sqrt hp.le]; ring
  · rw [lin,mul_assoc, mul_div_cancel₀ _ (by positivity)]

lemma loss_budget : q.buy * q.loss d + d.fee ≤ 8 * q.cost d := by
  rw [loss_expand,cost]
  have : 0 ≤ q.lin d := by
    cash [q.pos,q.weight,q.bank_one,d.casts,q.tail_pos] unfold [lin]
  linarith [d.fee_pos]

lemma cost_pos : 0 < q.cost d := by cash [q.loss_budget d,d.fee_pos,q.buy_pos,q.loss_pos d]

lemma blemish_le : q.blemish / q.vol ≤ q.premium d := by
  apply (div_le_iff₀ q.vol_pos).mpr
  calc
    q.blemish ≤ q.amp * (q.amp * (q.ℓ/q.s)) * q.taxLog d := by
      unfold blemish hor
      have := q.log_pos
      have := q.amp_pos
      have := q.s_pos
      have := q.pos
      gcongr
      · exact q.invWidth_bounds.2
      · exact q.tax_ge d
    _ = 1 * q.amp / q.s * q.taxLog d * q.vol := by unfold vol; ring
    _ ≤ _ := by
      cash [q.vol_pos,q.amp_pos,q.s_pos,d.casts,q.tax_pos d] unfold [premium]

lemma loss_floor : q.store * (q.blemish/q.vol + √d.η / √q.s) ≤ q.loss d := by
  cash [q.blemish_le d,q.store_pos,q.s_pos,q.bank_one,d.casts,q.tail_pos] unfold [loss]

lemma blemish_budget : q.blemish ≤ 64 * q.cost d := by
  have t := q.loss_floor d
  have h := q.vol_α
  rw [q.α_eq] at h
  have u : q.store * (q.blemish/q.vol) ≤ q.loss d := by cash [q.store_pos]
  calc
    q.blemish = 8 * (q.buy * (q.store * (q.blemish/q.vol))) := by
      rw [← h]
      field_simp [q.store_pos.ne', q.vol_pos.ne']
      ring
    _ ≤ 8 * (q.buy * q.loss d) := by gcongr; exact q.buy_pos.le
    _ ≤ _ := by linarith [q.loss_budget d,d.fee_pos]


lemma sticky_budget :
    d.N * (1+q.C) * (q.δ d*q.premium d + q.δ d^2*(1+q.C+d.N*q.tail)) ≤ q.loss d := by
  have h : 1 + q.C ≤ q.b := by cash [q.bank,q.clip]
  have := q.clip
  have := q.δ_pos d
  have := q.tail_pos
  have := q.premium_pos d
  have : 0 < (d.N:ℝ) := by cash [d.casts]
  have := q.s_pos
  have : 0 < q.b := by cash
  calc
    _ ≤ d.N * q.b * (q.δ d*q.premium d + q.δ d^2*(q.b+d.N*q.tail)) := by gcongr
    _ = q.store * (q.premium d + (q.b/d.N+q.tail) / √q.s) := by
      unfold store δ; field_simp
    _ ≤ q.loss d := by unfold loss store; gcongr 3; linarith [sqrt_nonneg d.η]

open intervalIntegral (integral_of_le integral_comp_neg)

lemma exp_integral : ∫ x in q.band, exp (-x) = q.invWidth := by
  rw [band, ← integral_of_le (by linarith [q.pos]), integral_comp_neg, integral_exp]
  simp only [invWidth,exp_neg,s]

lemma mass_eq : q.mass = q.m * q.s * q.invWidth := by
  simp_rw [mass,f,sub_eq_add_neg,exp_add, ← mul_assoc, integral_const_mul,exp_integral,s]

lemma mass_pos : 0 < q.mass := by
  rw [mass_eq]; exact mul_pos (mul_pos q.weight q.s_pos) q.invWidth_bounds.1

lemma hor_buy : q.buy * (q.hor / q.vol) = q.mass := by
  rw [← vol_α, mul_assoc, mul_div_cancel₀ _ q.vol_pos.ne', hor, ← mul_assoc, amp_α, mass_eq]


private lemma moment_eq (a : ℝ) :
    q.moment a = q.amp/8 * ∫ x in q.band, exp (-x/2+a*x) := by
  rw [moment,← integral_const_mul]
  congr 1; ext x
  rw [f,bankAt,amp,s, ←exp_half]
  have e : exp (q.x-x) * exp ((x-q.x)/2) * exp (a*x) =
      exp (q.x/2) * exp (-x/2+a*x) := by
    simp only [← exp_add]; congr 1; ring
  linear_combination q.b * q.m * e

lemma moment_plus : q.moment (1/2) = q.vol / 8 := by
  rw [moment_eq,band,← integral_of_le (by linarith [q.pos])]
  simp_rw [show ∀ x : ℝ, -x/2+1/2*x=0 by intro; ring, exp_zero,
    intervalIntegral.integral_const, smul_eq_mul]
  unfold vol; ring

lemma moment_minus : q.moment (-1/2) = q.hor / 8 := by
  rw [moment_eq]
  simp_rw [show ∀ x : ℝ, -x/2+ -1/2*x= -x by intro; ring, exp_integral]
  unfold hor; ring


end Strip

namespace Return
variable {e : Return} {q q' : Strip}

lemma Pair.amp_eq (h : e.Pair q q') :
    q'.amp = exp (-e.gap) * q.amp := by
  unfold Strip.amp Strip.s
  rw [h.x,h.m,h.b, ←exp_half, ←exp_half]
  have v : exp (-e.gap/2)*exp ((q.x-e.gap)/2) = exp (-e.gap)*exp (q.x/2) := by
    simp only [← exp_add]; congr 1; ring
  linear_combination 8 * q.b * q.m * v

lemma Pair.hor_eq (h : e.Pair q q') :
    q'.hor = q.hor := by
  simp only [Strip.hor,h.amp_eq,Strip.invWidth,Strip.s,h.x,h.ℓ]
  rw [show q.x-e.gap+q.ℓ=q.x+q.ℓ-e.gap by ring, exp_sub, exp_sub, exp_neg]
  field_simp

lemma error_nn (e : Return) (d : Recipe) (θ) : 0 ≤ e.error d θ := by
  cash [e.sign,d.jitter] unfold [error]

end Return

namespace Layout
variable {I E : Type} [Fintype I] (L : Layout I E)

lemma cover_eq : L.cover =
    (∑ i, (L.slot i).hor/8) * (∑ i, (L.slot i).vol/8) := by
  simp only [cover,moment,Strip.moment_minus,Strip.moment_plus]


lemma cover_nn : 0 ≤ L.cover := by
  rw [L.cover_eq]
  exact mul_nonneg (Finset.sum_nonneg (fun i _ => div_nonneg (L.slot i).hor_pos.le (by norm_num)))
    (Finset.sum_nonneg (fun i _ => div_nonneg (L.slot i).vol_pos.le (by norm_num)))

lemma mass_nn : 0 ≤ L.mass := Finset.sum_nonneg (fun _ _ => (Strip.mass_pos _).le)

lemma cost_nn : 0 ≤ L.cost := Finset.sum_nonneg (fun _ _ => (Strip.cost_pos ..).le)
