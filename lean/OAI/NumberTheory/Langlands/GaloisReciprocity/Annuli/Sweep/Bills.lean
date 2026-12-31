module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.LocalCore

/-!
Sweeping through price changes.

Terminal costs are paid by the bottom allowance via single-player deletions.
At a discount all rates decrease by price delta over mass; the discount
bound is paid by delta times energy plus the rebate, all multiplied by total
mass (and a small term for tolerance). The error potential does not change,
as only rates change. Thus for `theorem_sweep` it suffices to prove the
fixed-price result `Travel`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {I : Type} [Fintype I] [Nonempty I]

variable {R : Campaign p K I} {b : Board K I} {j : ℕ} {l t : ℝ} {i k : I}

namespace Campaign

variable (R)

def energy : ℝ := (R.a ^ 2 + R.P.V) / 2

def allowance (j : ℕ) : ℝ :=
  R.P.price j * (R.energy + R.h / R.g)
    + (∑ k ∈ range j, R.P.rebate k)
    + R.P.price 0 * terminalCoeff R.C

lemma initial_allowance :
    R.P.price 0 * terminalCoeff R.C + R.h ≤ R.allowance 0 := by
  have e : 0 ≤ R.energy := div_nonneg (add_nonneg (sq_nonneg _) R.sound.V_nonneg)
    (by norm_num)
  rw [allowance, range_zero, sum_empty, add_zero, add_comm]
  refine add_le_add ?_ le_rfl
  calc
    R.h = R.g * (R.h / R.g) := (mul_div_cancel₀ _ R.gpos.ne').symm
    _ ≤ _ := mul_le_mul (R.price_lo (Nat.zero_le _)) (le_add_of_nonneg_left e)
      (div_nonneg R.hpos.le R.gpos.le) (R.price_pos (Nat.zero_le _)).le

lemma next_allowance (hj : j < R.P.top) :
    R.P.delta j * R.energy + R.P.rebate j + R.h ≤
      R.allowance (j + 1) - R.allowance j := by
  have h : R.h ≤ R.P.delta j * (R.h / R.g) :=
    (mul_div_cancel₀ _ R.gpos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (R.sound.delta_ge j hj) (div_nonneg R.hpos.le R.gpos.le))
  rw [allowance, allowance, sum_range_succ]
  unfold Market.delta at *
  linarith only [h]

end Campaign

namespace Ready

lemma terminal_charge (r : Ready R b 0 l t) (hi : i ∈ b.s) :
    R.P.price 0 ^ 2 * terminalCoeff R.C / (2 * R.rate b 0 i) + R.h ≤
      b.m i * R.allowance 0 := by
  have h : R.P.price 0 ≤ b.m i * (2 * R.rate b 0 i) := by
    linarith only [r.rate_lo hi, r.load_le hi, R.sound.terminal i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left R.initial_allowance (r.pos hi).le)
  rw [mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left R.hpos.le (r.unit hi))
  rw [div_le_iff₀ (mul_pos (by norm_num) (r.rate_pos hi))]
  have w := mul_nonneg (R.price_pos r.top).le (coeff_pos R.cpos).le
  linarith only [mul_le_mul_of_nonneg_right h w]

lemma terminal_partial (r : Ready R b 0 l t) {s : Finset I} (hs : s ⊆ b.s) :
    R.F 0 (orders s b.x (R.rate b 0)) ≤ ∑ i ∈ s, b.m i * R.allowance 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [orders, image_empty, R.test.empty _ r.top, sum_empty]
  | @insert i s h ih =>
    rw [insert_subset_iff] at hs
    rw [orders_insert, sum_insert h]
    exact (sub_le_iff_le_add.mp (R.single r.top _ (r.allows hs.2) _ _
      (r.allowed hs.1))).trans (add_le_add (r.terminal_charge hs.1) (ih hs.2))

lemma terminal_bound (r : Ready R b 0 l t) :
    R.Bound b 0 (Fintype.card I * R.allowance 0) := by
  refine le_trans ?_ (le_add_of_nonneg_right r.penalty_nonneg)
  rw [← r.mass, sum_mul]
  exact r.terminal_partial (Subset.refl _)

private lemma coupon {δ m z a V w : ℝ} (hd : 0 < δ) (hm : 0 < m)
    (hz : z / (2 * δ) ≤ δ * V / 2 + w) :
    ((δ * a) ^ 2 + z) / (2 * (δ / m)) ≤ m * (δ * ((a ^ 2 + V) / 2) + w) := by
  rw [div_le_iff₀ (by positivity)] at hz ⊢
  rw [mul_assoc, mul_left_comm m, mul_left_comm m, mul_div_cancel₀ _ hm.ne']
  linarith only [hz]

variable (r : Ready R b (j + 1) (R.P.stage j) (R.P.stage j))
include r

lemma lower_level : Ready R b j (R.P.stage j) (R.P.stage j) :=
  r.level (Nat.le_of_succ_le r.top) le_rfl

omit r in
lemma diff (i) : R.rate b (j + 1) i - R.rate b j i = R.P.delta j / b.m i := by
  rw [Campaign.rate, Campaign.rate, Market.delta]
  ring

lemma diff_lo (hi : i ∈ b.s) : R.h ≤ R.rate b (j + 1) i - R.rate b j i := by
  rw [diff, le_div_iff₀ (r.pos hi)]
  exact (r.hmul hi).le.trans (R.sound.delta_ge j r.top)

lemma discount :
    R.cost b (j + 1) - R.cost b j ≤
      Fintype.card I * (R.allowance (j + 1) - R.allowance j) := by
  refine (R.test.discount j r.top b.s b.x (R.rate b (j + 1)) (R.rate b j)
    (fun _ => r.allowed) (fun _ => r.lower_level.allowed) (fun _ => r.diff_lo)).trans ?_
  rw [← r.mass, sum_mul]
  refine sum_le_sum fun i hi => le_trans ?_
    (mul_le_mul_of_nonneg_left (R.next_allowance r.top) (r.pos hi).le)
  rw [mul_add, diff]
  exact add_le_add
    (coupon (R.gpos.trans_le (R.sound.delta_ge j r.top)) (r.pos hi)
      (R.sound.rebate_ok j r.top i _ ((r.near hi).mono (r.lower hi))))
    (le_mul_of_one_le_left R.hpos.le (r.unit hi))

end Ready

namespace Campaign

lemma billed (travel : R.Travel) (j : ℕ) (hj : j ≤ R.P.top) :
    ∀ b, Ready R b j (R.P.stage j) (R.P.stage j) →
      R.Bound b j (Fintype.card I * R.allowance j) := by
  induction j with
  | zero => exact fun _ => Ready.terminal_bound
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    apply travel _ hj _ (R.P.stage j) _ (R.sound.stage_mono _ _ (Nat.zero_le _) hj')
      (R.sound.stage_mono _ _ (Nat.le_succ j) hj) le_rfl
      (R.sound.stage_rat j hj') (R.sound.stage_rat _ hj)
    intro b r
    have low := ih hj' b r.lower_level
    rw [Bound] at low ⊢
    linarith only [r.discount, low]

variable (R)

def roots : Board K I :=
  ⟨univ, R.P.z, fun _ => 1, fun i k => if i = k then R.P.start else R.P.pair i k⟩

lemma roots_self (i) : R.roots.d i i = R.P.start := ite_eq_left rfl

lemma roots_sum (i : I) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ k ∈ R.roots.s, f (R.roots.d i k) * R.roots.m k =
      f R.P.start + ∑ k, f (R.P.pair i k) := by
  have he : (∑ k, if i = k then f R.P.start else 0) = f R.P.start := by simp
  rw [← he, ← sum_add_distrib]
  refine sum_congr (show R.roots.s = _ from rfl) fun k _ => ?_
  change f (if i = k then _ else _) * 1 = _
  rw [mul_one]
  split
  · subst k
    rw [R.sound.pair_self, hf, add_zero]
  · rw [zero_add]

lemma roots_cap (i : I) (v : ℝ) (hv : 0 ≤ v) (hs : v ≤ R.P.start) :
    R.roots.cap i v = R.P.load i v := by
  rw [Board.cap, Plan.load,
    R.roots_sum i (min · v) (min_eq_left hv), min_eq_right hs]

lemma roots_rate :
    R.rate R.roots R.P.top = R.P.rootRate R.P.off := by
  ext i
  have h : R.roots.load i = R.P.start + R.P.off i := R.roots_sum i id rfl
  rw [rate, Market.rootRate, h, R.roots_self, show R.roots.m i = 1 from rfl, div_one]
  ring

lemma roots_ready : Ready R R.roots R.P.top R.P.start R.P.start where
  top := le_rfl
  bottom := R.stage_le (Nat.zero_le _)
  ordered := le_rfl
  stage := le_rfl
  unit _ := le_rfl
  rational _ := RatDepth.one
  mass := by simp [roots]
  near {i} _ := by rw [show R.roots.x = R.P.z from rfl, sub_self]; exact deep_zero
  sep {i k} _ _ h := by
    rw [show R.roots.d i k = R.P.pair i k from ite_eq_right h]
    exact R.sound.pair_depth i k h
  nn _ _ := ite_nonneg R.start_nonneg (R.sound.pair_nonneg _ _)
  self _ := Or.inl (R.roots_self _)
  max {i k} _ _ := by
    rcases eq_or_ne i k with rfl | h
    · exact le_rfl
    rw [R.roots_self, show R.roots.d i k = R.P.pair i k from ite_eq_right h]
    exact R.sound.pair_le i k
  cap _ v hv hs := (R.roots_cap _ v hv hs).le

lemma roots_penalty : R.penalty R.roots ≤ Fintype.card I * R.weight R.C := by
  have e : ∑ _i : I, R.weight R.C = Fintype.card I * R.weight R.C := by simp
  rw [← e]
  refine sum_le_sum fun i hi => ?_
  rw [show R.roots.m i = 1 from rfl, one_pow, mul_one]
  exact R.weight_mono (le_trans (sub_nonneg.mp (R.gpos.le.trans
    (R.roots_ready.surplus hi))) (R.sound.price_le _ le_rfl))

lemma collect (travel : R.Travel) (ε : ℝ) (hw : R.weight R.C ≤ ε / 2)
    (hh : R.C * (R.h / R.g) ≤ ε / 2) :
    R.F R.P.top (orders univ R.P.z (R.P.rootRate R.P.off)) ≤
      Fintype.card I * (R.P.price R.P.top * (R.a ^ 2 + R.P.V) / 2 +
        (R.P.rebates + R.P.price 0 * terminalCoeff R.C + ε)) := by
  rw [← R.roots_rate]
  refine (R.billed travel _ le_rfl R.roots R.roots_ready).trans
    ((add_le_add le_rfl R.roots_penalty).trans ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hz := (mul_le_mul_of_nonneg_right (R.sound.price_le _ le_rfl)
    (div_nonneg R.hpos.le R.gpos.le)).trans hh
  rw [allowance, energy, Plan.rebates, mul_add]
  linarith only [hz, hw]

end Campaign

namespace Plan.Sound

variable {P : Plan p K I} {C g : ℝ}

omit [Fact p.Prime]
omit [Nonempty I] in
lemma off_le (s : P.Sound C g) (i : I) : P.off i + g ≤ P.price P.top := by
  refine (add_le_add ?_ le_rfl).trans (s.load_le _ le_rfl i)
  exact le_trans (sum_le_sum fun k _ => le_min le_rfl (s.pair_le i k))
    (le_add_of_nonneg_left (s.stage_nonneg.trans (s.stage_mono _ _ (Nat.zero_le _) le_rfl)))

lemma fits (s : P.Sound C g) (hc : 0 ≤ C) (hg : 0 < g) (h : ℝ)
    (hlo : h ≤ g) (hhi : C < h⁻¹) (hcap : C ^ 2 * C ≤ h⁻¹) :
    P.Fits h where
  open_dom := s.open_dom
  price_allowed _ hj :=
    ⟨hlo.trans (s.price_lo hj), (s.price_le _ hj).trans hhi.le⟩
  norm_le _ hj z hz := (s.capped _ hj z hz).trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hg.le.trans (s.price_lo hj)) (s.price_le _ hj) 2) hc).trans hcap)

omit [Nonempty I] in
lemma orders_allowed (s : P.Sound C g) (h : ℝ) (hlo : h ≤ g) (hhi : C < h⁻¹)
    (i : I) : (P.z i, P.rootRate P.off i) ∈ P.allows h := by
  refine ⟨s.in_dom i _ ?_, hlo.trans (le_sub_iff_add_le'.mpr (s.off_le i)), ?_⟩
  · change BLine.pt (P.z i) (P.z i) ≤ _
    rw [BLine.pt_apply, dist_self]
    exact pRad_nonneg _ _
  exact (sub_le_self _ (sum_nonneg fun k _ => s.pair_nonneg i k)).trans
    ((s.price_le _ le_rfl).trans hhi.le)

end Plan.Sound

open Topology

lemma claim_of_travel (val : RatValue p K)
    (travel : ∀ (I : Type) [Fintype I] [Nonempty I] (R : Campaign p K I), R.Travel) :
    Claim p K := by
  intro C g ε hc hg he
  have Cpos := zero_lt_one.trans_le hc
  have e2 : 0 < ε / 2 := half_pos he
  let E := Real.exp (32 * C / g)
  let A := errorFactor C g
  have den : 0 < A * E := mul_pos (errorFactor_pos Cpos hg) (Real.exp_pos _)
  refine ⟨min (1 / 2) (ε / 2 / (A * E)), lt_min (by norm_num) (div_pos e2 den), fun n => ?_⟩
  have tend : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have low : ∀ᶠ h in 𝓝[>] (0:ℝ), h * n < g :=
    (tend.mul_const _).eventually (gt_mem_nhds (by rwa [zero_mul]))
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), C * (h / g) ≤ ε / 2 :=
    ((tend.div_const _).const_mul _).eventually
      (ge_mem_nhds (by rwa [zero_div, mul_zero]))
  filter_upwards [low, small, tend.eventually (ge_mem_nhds hg),
    tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop C),
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (C ^ 2 * C)),
    self_mem_nhdsWithin] with h hl hs hlo hhi hcap hp
  intro J _ _ P size s hstart T Tpos hT
  refine ⟨s.fits Cpos.le hg h hlo hhi hcap, s.orders_allowed h hlo hhi,
    fun a ha F test => ?_⟩
  have shift := pow_le_pow_left₀ ((half_pos Tpos).le.trans ha.1)
    (ha.2.trans (show 5 * T / 2 ≤ 3 * C by linarith only [Tpos, hT])) 2
  obtain ⟨tiny, hw⟩ := le_min_iff.mp hstart
  let run : Campaign p K J :=
    ⟨P, C, g, s, hc, hg, tiny.trans_lt (by norm_num), val, h, hp, hhi,
      size.symm ▸ hl, a, shift, F, test⟩
  refine run.collect (travel J run) ε ?_ hs
  rw [Campaign.weight, mul_comm _ run.P.start, mul_assoc]
  exact (le_div_iff₀ den).mp hw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
