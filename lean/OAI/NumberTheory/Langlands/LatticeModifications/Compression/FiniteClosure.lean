module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Existence and estimates for the limiting activation deficit

From readout convergence (applied to the reduced coordinate) and
thermal calibration.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN _root_.Filter Topology

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
  {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
  {w T : ℝ} {m : Msg ι B M} {J : Mark ι B D} {x : State H D.lab}

/-- A bound on the reduced coordinate, useful near activation. -/
lemma Stage.Valid.reduced_sq_le [ActAPI] {s : Stage ι B} (hs : s.Valid m J)
    (hx : OK w m J T x) :
    reduced T (s.input m J T x) ^ 2 ≤
      T ^ 2 * rate H M / 4 + T * deficit T (s.input m J T x) := by
  rw [ActAPI.reduced_sq hx.nonneg, hs.norm_input hx, hs.lon_input hx, Box.netSq, Box.netLen]
  linear_combination hx.caps.norm_sq_le + T ^ 2 * (s.b.debtLen_le hx.good.toBasic m.smooth)


omit [Fintype ι] in
private lemma zero_digit (hx : OK w m J 0 x) : x = 0 := by
  rw [hx.caps.eq_anchor, anchor_zero]

private lemma trial_zero (hx : OK w m J 0 x) {t : Trial ι B M} {ε} (ht : t.Good m J ε) :
    t.input m J 0 x = 0 := by
  rw [zero_digit hx]
  exact ht.valid.input_zero hx.good (t.mark_valid hx.mark)

private lemma deficit_zero {A N : Lab finiteKit} :
    deficit 0 (0 : State H ((A.prod N).prod M)) = 0 := by
  simp [deficit]

namespace OK

variable [Finite B] [RealAPI] [ReadAPI] (hx : OK w m J T x)
include hx

lemma tendsto_compress :
    Tendsto (fun t : Trial ι B M => extract T (t.input m J T x)) (trials m J)
      (𝓝 (compress m J T x)) :=
  hx.y.converges

lemma tendsto_red :
    Tendsto (fun t : Trial ι B M => reduced T (t.input m J T x)) (trials m J)
      (𝓝 (red m J T x)) :=
  hx.r.converges

lemma red_nonneg : 0 ≤ red m J T x := by
  have := trials_neBot hx.msg hx.mark
  exact ge_of_tendsto' hx.tendsto_red (fun _ => Real.sqrt_nonneg _)

variable [ThermalAPI] [ActAPI]

private lemma tendsto_balance :
    Tendsto (fun t : Trial ι B M => T * deficit T (t.input m J T x)) (trials m J)
      (𝓝 ((red m J T x) ^ 2 - (calSq w m J T x - T * calLen w m J T x + T ^ 2 * rate H M / 4))) := by
  refine ((hx.tendsto_red.pow 2).sub ((hx.tendsto_sq.sub
    (hx.tendsto_len.const_mul T)).add_const _)).congr ?_
  intro t
  rw [ActAPI.reduced_sq hx.nonneg]
  ring

lemma tendsto_cost :
    Tendsto (fun t : Trial ι B M => deficit T (t.input m J T x)) (trials m J)
      (𝓝 (cost m J T x)) := by
  have := trials_neBot hx.msg hx.mark
  suffices ∃ z, Tendsto (fun t : Trial ι B M => deficit T (t.input m J T x))
      (trials m J) (𝓝 z) by
    obtain ⟨z, h⟩ := this
    rw [cost, h.limUnder_eq]; exact h
  by_cases h : T = 0
  · subst T
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_good zero_lt_one] with t ht
    rw [trial_zero hx ht, deficit_zero]
  · exact ⟨_, (hx.tendsto_balance.div_const T).congr (fun _ => mul_div_cancel_left₀ _ h)⟩

lemma red_sq :
    (red m J T x) ^ 2 =
      calSq w m J T x - T * calLen w m J T x + T ^ 2 * rate H M / 4 + T * cost m J T x := by
  have := trials_neBot hx.msg hx.mark
  exact sub_eq_iff_eq_add'.mp
    (tendsto_nhds_unique hx.tendsto_balance (hx.tendsto_cost.const_mul T))

lemma red_sq_le :
    (red m J T x) ^ 2 ≤ T ^ 2 * rate H M / 4 + T * cost m J T x := by
  have := trials_neBot hx.msg hx.mark
  refine le_of_tendsto_of_tendsto (hx.tendsto_red.pow 2)
    (tendsto_const_nhds.add (hx.tendsto_cost.const_mul T)) ?_
  filter_upwards [eventually_good zero_lt_one] with t ht
  exact ht.valid.reduced_sq_le (hx.trial t)

lemma cost_nonneg : 0 ≤ cost m J T x := by
  by_contra! h
  obtain ⟨t, ft, ht, lt⟩ := ((trials_full_frequently hx.msg hx.mark).and_eventually
    ((eventually_good zero_lt_one).and (hx.tendsto_cost.eventually (gt_mem_nhds h)))).exists
  have := hx.good.split
  exact not_lt_of_ge (ActAPI.activation _ _
    ((ht.valid.laws (hx.trial t)).ready ft)).nonneg lt

lemma zero_time (h : T = 0) :
    x = 0 ∧ compress m J T x = 0 ∧ cost m J T x = 0 := by
  subst T
  have := trials_neBot hx.msg hx.mark
  refine ⟨zero_digit hx, tendsto_nhds_unique_of_eventuallyEq hx.tendsto_compress
    tendsto_const_nhds ?_, tendsto_nhds_unique_of_eventuallyEq hx.tendsto_cost
    tendsto_const_nhds ?_⟩
  · filter_upwards [eventually_good zero_lt_one] with t ht
    rw [trial_zero hx ht, extract, mul_zero, Tits.ray_zero, split_zero]
  · filter_upwards [eventually_good zero_lt_one] with t ht
    rw [trial_zero hx ht, deficit_zero]

end OK

namespace Trial

/-- Metric error of a trial. -/
@[expose] def radius (ι : Type) (ε : ℝ) :=
  realC * dimCost ι * ε ^ (1 / 16 : ℝ)

/-- Cost error when one side has reduced coordinate bounded by C
(relative to time and rate). -/
@[expose] def price (ι : Type) (ε C : ℝ) :=
  radius ι ε * (2 * C + radius ι ε) + 2 * drift ι ε

omit [Fintype ι] in
lemma radius_nonneg [RealAPI] {ε : ℝ} (he : 0 ≤ ε) : 0 ≤ radius ι ε := by
  have := one_le_realC
  unfold radius dimCost
  positivity

omit [Fintype ι] in
lemma tendsto_radius : Tendsto (radius ι) (𝓝 0) (𝓝 0) := by
  have h : Continuous (radius ι) := by unfold radius; fun_prop (disch := norm_num)
  simpa [radius, Real.zero_rpow] using h.tendsto 0

omit [Fintype ι] in
lemma tendsto_price (C : ℝ) : Tendsto (fun ε => price ι ε C) (𝓝 0) (𝓝 0) := by
  have r := tendsto_radius (ι := ι)
  simpa only [price, zero_mul, mul_zero, add_zero] using
    (r.mul (tendsto_const_nhds (x := 2 * C) |>.add r)).add
      ((tendsto_drift (ι := ι)).const_mul 2)

private lemma algebra {w T e a x y d C u v : ℝ}
    (hw : 0 ≤ w) (hp : 0 < T) (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (eq : T * d = x ^ 2 - y ^ 2 + T ^ 2 * (u - v))
    (hu : |u| ≤ a * w) (hv : |v| ≤ a * w)
    (err : |x - y| ≤ e * T * √w)
    (bound : x ≤ C * T * √w ∨ y ≤ C * T * √w) :
    |d| ≤ (e * (2 * C + e) + 2 * a) * T * w := by
  have sum : x + y ≤ (2 * C + e) * T * √w := by
    rcases bound with h|h <;> linarith [abs_le.mp err]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, eq, abs_of_pos hp, sq_sub_sq x y, mul_comm (x + y)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg T), abs_of_nonneg (add_nonneg hx hy)]
  refine (add_le_add (mul_le_mul err sum (add_nonneg hx hy) (by positivity))
    (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add hu hv)) (sq_nonneg T))).trans ?_
  linear_combination (e * (2 * C + e) * T ^ 2) * Real.sq_sqrt hw


variable [Finite B] [RealAPI] [ReadAPI] {t : Trial ι B M} {ε : ℝ}

lemma Good.reduced_error (ht : t.Good m J ε) (hx : OK w m J T x)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 2) :
    |reduced T (t.input m J T x) - red m J T x| ≤ radius ι ε * T * √w := by
  rw [abs_sub_comm]
  exact hx.r.trial he he' ht

lemma Good.cost_error [ThermalAPI] [ActAPI] (ht : t.Good m J ε)
    (hx : OK w m J T x) (he : 0 ≤ ε) (he' : ε ≤ 1 / 2) {C : ℝ}
    (bound : reduced T (t.input m J T x) ≤ C * T * √w ∨ red m J T x ≤ C * T * √w) :
    |deficit T (t.input m J T x) - cost m J T x| ≤ price ι ε C * T * w := by
  rcases hx.nonneg.eq_or_lt with h | h
  · subst T
    simp only [trial_zero hx ht, deficit_zero, (hx.zero_time rfl).2.2]
    simp
  obtain ⟨hu, hv⟩ := ht.ledger hx.msg hx.mark hx.good he he'
  refine algebra hx.pos.le h (radius_nonneg he) (Real.sqrt_nonneg _) hx.red_nonneg
    ?_ hu hv (ht.reduced_error hx he he') bound
  unfold Trial.netLen Trial.netSq
  erw [ActAPI.reduced_sq hx.nonneg, hx.red_sq, Trial.input,
    ht.valid.norm_input (hx.trial t), ht.valid.lon_input (hx.trial t)]
  unfold calSq calLen
  ring

end Trial

private abbrev sizeLog (A : Lab finiteKit) := Real.log (Nat.card A)

private lemma anchor_bound {A : ALab finiteKit} {y : State H A.lab}
    (g : Good H w) (h : Caps A y 0 T) :
    dist y 0 ≤ √(sizeLog A.lab) * T * √w := by
  have p := h.dist_anchor_le
  rw [anchor_zero, sub_zero, g.rate, Real.sqrt_mul g.pos.le] at p
  exact p.trans (by unfold sizeLog; exact le_of_eq (by ring))

private lemma norm_bound {s : Stage ι B} (hs : s.Valid m J) (hx : OK w m J T x) :
    dist (s.input m J T x) 0 ≤
      (√(sizeLog s.a.C.lab) + √(sizeLog s.b.noise.lab)) * T * √w := by
  have := hx.good.split
  have := hx.good.control
  have ha := anchor_bound hx.good (hs.covers.caps_signal hx.mark hx.caps)
  have hb := anchor_bound hx.good (s.b.caps_thermal hx.nonneg)
  rw [Stage.input, dist_push_zero, add_mul, add_mul]
  conv_lhs => rw [← zero_tens_zero, ← Box.W_zero]
  exact (dist_tens_le ..).trans (add_le_add ha ((s.b.norm_W_le ..).trans hb))

variable [ReadAPI]

private lemma reduced_bound {s : Stage ι B} (hs : s.Valid m J) (hx : OK w m J T x) :
    reduced T (s.input m J T x) ≤
      (√(sizeLog s.a.C.lab) + √(sizeLog s.b.noise.lab) +
        √(sizeLog M / 4 + sizeLog s.b.noise.lab)) * T * √w := by
  obtain ⟨P, hp⟩ := ReadAPI.reduced_ok hx.good hx.nonneg M
  have h := (P.lip (s.input m J T x) 0).trans (norm_bound hs hx)
  rw [hp, Real.dist_eq] at h
  apply (sub_le_iff_le_add.mp (abs_le.mp h).2).trans
  dsimp only
  rw [reduced, deficit, Tits.busemann_self, sub_zero, dist_self, lon_zero,
    hx.good.rate, hx.good.rate]
  let d := sizeLog M / 4 + sizeLog s.b.noise.lab
  rw [show (0:ℝ) ^ 2 - T * 0 + T ^ 2 * (w * sizeLog M) / 4 + T * (T * (w * sizeLog s.b.noise.lab)) =
    T ^ 2 * (w * d) by unfold d; ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul hx.pos.le, Real.sqrt_sq hx.nonneg]
  dsimp [d]
  exact le_of_eq (by ring)

variable [Finite B] [RealAPI]

lemma red_uniform (hm : m.Valid) (hv : J.Valid) :
    ∃ C : ℝ, ∀ {H : Geo finiteKit} {w T : ℝ} {x : State H D.lab},
      OK w m J T x → red m J T x ≤ C * T * √w := by
  have pos : (0:ℝ) < 1 / 2 := by norm_num
  obtain ⟨t, ht, _⟩ := exists_trial hm hv pos
  refine ⟨√(sizeLog t.stage.a.C.lab) + √(sizeLog t.stage.b.noise.lab) +
    √(sizeLog M / 4 + sizeLog t.stage.b.noise.lab) + Trial.radius ι (1 / 2), ?_⟩
  intro H w T x hx
  rw [add_mul, add_mul _ (_ * T)]
  have e := ht.reduced_error hx pos.le le_rfl
  rw [abs_sub_comm] at e
  exact (sub_le_iff_le_add'.mp (abs_le.mp e).2).trans
    (add_le_add_left (reduced_bound ht.valid (hx.trial t)) _)

variable [ThermalAPI] [ActAPI]

lemma trial_laws (hm : m.Valid) (hv : J.Valid) : TrialLaws m J where
  full := exists_trial hm hv
  uniform := by
    intro ε pos
    obtain ⟨C, hC⟩ := red_uniform hm hv
    have h : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 1 / 2 ∧
        Trial.radius ι δ ≤ ε ∧ Trial.price ι δ C ≤ ε :=
      ((eventually_le_nhds (by norm_num : (0:ℝ) < 1 / 2)).and
        ((Trial.tendsto_radius.eventually (ge_mem_nhds pos)).and
          ((Trial.tendsto_price C).eventually (ge_mem_nhds pos)))).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, hδ, small, r, p⟩ := (eventually_mem_nhdsWithin.and h).exists
    change 0 < δ at hδ
    refine ⟨δ, hδ, ?_⟩
    intro t ht H w g T x cap
    have hx : OK w m J T x := ⟨g, hm, hv, cap⟩
    rw [dist_comm]
    have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r cap.le)
      (Real.sqrt_nonneg w)
    exact ⟨(hx.y.trial hδ.le small ht).trans bound,
      (ht.reduced_error hx hδ.le small).trans bound,
      (ht.cost_error hx hδ.le small (.inr (hC hx))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p cap.le) g.pos.le)⟩

/-- Finite API closure. -/
theorem finiteAPI : FiniteAPI where
  stages hx hs := hs.laws hx
  trials := trial_laws
  covers hv hc := hc.laws hv

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
