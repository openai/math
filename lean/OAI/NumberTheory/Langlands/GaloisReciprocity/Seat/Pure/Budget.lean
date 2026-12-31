module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.FrontVariance

/-!
# Response cost and variance

Two specialization gain bounds: sending through an arbitrary piece
of the payload on one side, and comparing to a whole scalar payload
and paying for the resulting reaction.
Also variance comparisons via the same rebates: static testing,
and an upper bound for increments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure

open ArithmeticIntersections Arith _root_.MeasureTheory Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} [Compatible R]
variable {S : Seat R K} {P : S.Peeler} {C : R.Bundle}
variable {A A' L : Profile K.G} {B B' : S.Ink C}


namespace Watch

variable (h : Watch P A B L)
include h

variable {w : ℝ} {y : S.Ecut C w}

/-! ### Send bound -/

/-- Residue may be larger than the reaction at fixed width, but
the error fits within the lag in the primal rank. -/
private theorem exposure (hw : (A+L).mass < w) (hy : y ≤ S.slot C w L) (t : ℝ) :
    rk (S.rise C B t w ⊓ y) - rk (S.react C B L t w ⊓ y) ≤ lag B w t := by
  obtain ⟨ha,hl⟩ := pair_width hw
  have hr := h.le_residue t (max_lt ha hl)
  have hr' : S.react C B L t w ≤ S.rise C B t w := hr.trans inf_le_left
  have k := gap_mono_left (inf_le_inf (le_refl (S.rise C B t w)) hy) (S.react C B L t w)
  rw [gap, gap, inf_eq_right.mpr (show S.react C B L t w ≤
      S.rise C B t w ⊓ S.slot C w L from hr),
    h.rank_react t hl, h.image_mass, inf_right_comm, inf_eq_right.mpr hr', mul_comm] at k
  exact k.trans (sub_le_iff_le_add'.mpr ((h.steady t).exit_upper ha hl.le))

private theorem residual (hw : (A+L).mass < w) (hy : y ≤ S.slot C w L) (t : ℝ) :
    rk ((S.ET C w).degree.course (B w ⊔ y).ofDual t) ≤
      w * S.kappa C B t - rk y + rk (S.react C B L t w ⊓ y) := by
  have hi : (S.ET C w).degree.course (B w ⊔ y).ofDual t ≤ (S.rise C B t w ⊔ y).ofDual := by
    refine le_inf ?_ ((Degree.course_le ..).trans inf_le_right)
    change _ ≤ level B w t
    rw [level_eq]
    exact Degree.course_mono _ inf_le_left _
  refine (rk_mono hi).trans ?_
  have hw₀ := (A+L).mass_nonneg.trans hw.le
  rw [h.rk_kernel hw₀]
  have k := h.exposure hw hy t
  rw [lag, count, level, h.rk_kernel hw₀] at k
  linarith only [k, rk_sup_add_rk_inf (S.rise C B t w) y]

private theorem capacity (hw : (A+L).mass < w) (hy : y ≤ S.slot C w L) :
    (S.ET C w).degree.capacity (B w ⊔ y).ofDual A.moment ≤
      w * fluence (S.kappa C B) A.moment - A.moment * rk y +
        ∫ t in (0:ℝ)..A.moment, rk (S.react C B L t w ⊓ y) := by
  have h₀ : (S.ET C w).degree.capacity (B w ⊔ y).ofDual 0 = 0 := by
    rw [← Degree.upside_bot]
    exact upside_early (h.et h.coef ((A+L).mass_nonneg.trans hw.le)) _ le_rfl
  have ha : Antitone (fun t => rk (S.react C B L t w ⊓ y)) :=
    fun _ _ ht => rk_mono (inf_le_inf (h.antitone (pair_width hw).2 ht) le_rfl)
  have hb : IntervalIntegrable (fun t => w * S.kappa C B t) volume 0 A.moment :=
    h.front.mono.intervalIntegrable.const_mul _
  have k := intervalIntegral.integral_mono A.moment_nonneg
    ((S.ET C w).degree.course_rk_monotone _).intervalIntegrable
    ((hb.sub intervalIntegrable_const).add ha.intervalIntegrable) (h.residual hw hy)
  rw [← Degree.capacity_sub_eq_integral, h₀, sub_zero,
    intervalIntegral.integral_add (hb.sub intervalIntegrable_const) ha.intervalIntegrable,
    intervalIntegral.integral_sub hb intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at k
  exact k

theorem send (hw : A.mass + L.mass < w) (y : S.Ecut C w)
    (hy : y ≤ S.slot C w L) (hfin : S.ht C w y ≠ ⊤) :
    S.ht C w (B w) - S.ht C w (B w ⊔ y) ≤ S.deficit C A B +
      ↑(∫ t in (0:ℝ)..A.moment, rk (S.react C B L t w ⊓ y)) := by
  rw [← Profile.mass_add] at hw
  have ha := (pair_width hw).1
  have hp := (h.paid ha).sup (settled_iff.mpr hfin)
  have k := ((S.ET C w).degree.gain_le_capacity _ hp.paid le_rfl).trans (h.capacity hw hy)
  rw [gain_eq, h.rk_kernel ((A+L).mass_nonneg.trans hw.le), h.front.late le_rfl] at k
  have hr : rk (B w ⊔ y) ≤ (S.occ C A B).mass + rk y := by
    rw [← h.rk_read h.read ha, ← rk_sup_add_rk_inf]
    exact le_add_of_nonneg_right (rk_nonneg _)
  rw [← (h.paid ha).coe, ← hp.coe, ← h.coe_fee,
    ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, h.price_read ha, h.fee_eq]
  linarith only [k, mul_le_mul_of_nonneg_left hr A.moment_nonneg]

/-! ### Integrated budget -/

variable {v : ℝ}

omit h in
private theorem lsc {g : ℝ → S.Ecut C v} {x : S.Ecut C v} (hg : Tendsto g atTop (𝓝 x)) :
    S.ht C v x ≤ liminf (fun w => S.ht C v (g w)) atTop := by
  rw [le_liminf_iff]
  intro y hy
  rw [ht, EReal.lt_neg_comm] at hy
  filter_upwards [hg.eventually (Coherent.usc _ _ _ hy)] with w hw
  exact EReal.lt_neg_comm.mpr hw

theorem debit (t : ℝ) (hv : L.mass < v) :
    S.deficit C L (S.react C B L t) = S.ht C v (S.react C B L t v) +
      ↑((L.mass - v) * (image B L t).moment) := by
  rw [Seat.deficit, h.affine C h.coef h.payload.regular (h.read_react t) hv,
    add_assoc, ← EReal.coe_add, moment_eq (h.profile t), h.image_moment,
    ← h.rk_read (h.read_react t) hv, h.rank_react t hv, h.image_mass]
  ring_nf

theorem debit_noise (t : ℝ) :
    S.deficit C L (S.react C B L t) + liminf (noise B L t) atTop ≤
      liminf (fun w => (grant A B L t w : EReal)) atTop := by
  obtain ⟨q,hq,ha⟩ := h.arc L
  obtain ⟨v,hv⟩ := exists_gt L.mass
  have hl := lsc (h.converges t hv (h.phase.subset hq))
  let m := (image B L t).moment
  have hc : ((L.mass-v)*m : ℝ) ≤ liminf (fun _ : ℝ => (((L.mass-v)*m:ℝ) : EReal)) atTop :=
    (liminf_const _).ge
  rw [h.debit t hv]
  refine (add_le_add ((add_le_add hl hc).trans EReal.le_liminf_add) le_rfl).trans
    (EReal.le_liminf_add.trans (liminf_le_liminf ?_))
  filter_upwards [eventually_gt_atTop (A+L).mass, eventually_ge_atTop v] with w hw hvw
  have hrad := h.radix_loss h.coef h.payload.regular (h.under t) hq ha hv
    (max_lt (pair_width hw).1 (pair_width hw).2) hvw
  have hu := add_le_add ((add_le_add hrad le_rfl).trans (h.pressure hw t))
    (le_refl (((L.mass-w)*m : ℝ):EReal))
  rw [← EReal.coe_add,
    show grant A B L t w + (w - L.mass)*(image B L t).moment + (L.mass-w)*m =
      grant A B L t w by unfold m; ring,
    add_right_comm _ (noise B L t w), add_assoc (S.ht ..), ← EReal.coe_add,
    show (w-v)*(image B L t).moment + (L.mass-w)*m = (L.mass-v)*m by unfold m; ring] at hu
  exact hu

/-- Fatou on the measurable upper bound, not requiring any
measurability in the target of the budget bound. -/
theorem budget :
    (∫⁻ t in Set.Ioc (0:ℝ) A.moment,
      (S.deficit C L (S.react C B L t) + liminf (noise B L t) atTop).toENNReal)
      ≤ ENNReal.ofReal
        ((A.moment + L.moment) * fee A B +
          A.moment * C.rank * ((K.energy L).toReal + A.moment * L.mass)) := by
  let g w t := allowance A B L + L.moment * lag B w t
  have hm (w) : Measurable (fun t => ENNReal.ofReal (g w t)) :=
    (measurable_const.add (measurable_const.mul
      ((measurable_const.mul h.front.mono.measurable).sub
        (count_mono B w).measurable))).ennreal_ofReal
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.frequently ?_)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have mono : Monotone EReal.toENNReal := fun _ _ => EReal.toENNReal_le_toENNReal
    apply (mono (h.debit_noise t)).trans
    rw [mono.map_liminf_of_continuousAt _ EReal.continuous_toENNReal.continuousAt]
    simp_rw [grant_eq ht.2]
    exact le_rfl
  · filter_upwards [eventually_gt_atTop A.mass] with w hw
    have hi := (h.lag_integrable w 0 A.moment).const_mul L.moment
    have hi' : IntervalIntegrable (g w) volume 0 A.moment :=
      intervalIntegrable_const.add hi
    have hg (t) : 0 ≤ g w t :=
      add_nonneg h.allowance_nonneg (mul_nonneg L.moment_nonneg (h.lag_nonneg hw t))
    rw [← ofReal_integral_eq_lintegral_ofReal hi'.1 (.of_forall hg),
      ← intervalIntegral.integral_of_le A.moment_nonneg]
    unfold g
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const, smul_eq_mul, allowance,
      intervalIntegral.integral_const_mul, h.integral_lag hw]
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_nonneg L.moment_nonneg (h.put_nonneg hw A.moment)]

/-- All the single-payload laws. -/
theorem reaction : ReactionLaw P C A B L where
  read := h.read_react
  uniform t := (h.profile t).mono fun z hz => hz.trans (h.image_apply t z)
  antitone := h.antitone
  rel := h.rel
  le_rise ha hl t := (h.le_residue t (max_lt ha hl)).trans inf_le_left
  tendsto_gap := h.vanish
  restrict hk hl t := h.restrict hk hl t
  send := h.send
  budget := h.budget

end Watch

/-! ### Potential via rebate comparisons -/

variable {w : ℝ}

/-- Score at t of a settled cut (generic heights). -/
abbrev score (x : S.Ecut C w) (t : ℝ) : ℝ := (S.ET C w).degree.gain t x.ofDual

private theorem compare (B : S.Ink C) {x y : S.Ecut C w}
    (hx : Settled x) (hy : Settled y) (hi : B w ≤ x ⊔ y) (t : ℝ) :
    score x t + score y t ≤ cap B w t + score (x ⊓ y) t := by
  rw [add_comm (cap ..)]
  exact (Degree.gain_sup_inf _ t hx.paid hy.paid).trans
    (add_le_add le_rfl (Degree.gain_le_capacity _ _ (hx.sup hy).paid hi))

theorem Live.score_limit (h : Live A B) (t : ℝ) :
    Tendsto (fun w => score (B w) t / w) atTop (𝓝 (-flash A B + t * C.rank)) := by
  have k : Tendsto (fun w => C.rank - (S.occ C A B).mass / w) atTop (𝓝 (C.rank - 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).const_sub _
  rw [sub_zero] at k
  apply (h.tendsto_price.neg.add (k.const_mul t)).congr'
  filter_upwards [eventually_gt_atTop A.mass] with w hw
  rw [score, gain_eq, h.rk_read_kernel hw, add_div, neg_div, mul_div_assoc, sub_div,
    mul_div_cancel_left₀ _ (A.mass_nonneg.trans_lt hw).ne']

private theorem World.static (h : World S) {z : C.Cutᵒᵈ} (hz : C.Clear z.ofDual)
    (hw : 0 ≤ w) :
    Settled (S.st C w z) ∧ ∀ t, score (S.st C w z) t = w * (t * C.rank - t * rk z) := by
  have hk : rk z = C.rank - rk z.ofDual := by
    change _ = len R.G C.gen - _
    simpa [Ranked.dualOffset_eq, Sb.rk_top] using rk_toDual z.ofDual
  have e : (S.st C w z).ofDual = Sb.tensor ⊤ z.ofDual := by rw [Sb.top_tensor]; rfl
  change C.d z.ofDual = 0 at hz
  have hd : (S.ET C w).degree (S.st C w z).ofDual = 0 := by
    rw [e, Bundle.degree_apply,
      Bundle.d_tensor (Bundle.paid_iff.mp (Degree.paid_top (S.t.T w).degree))
        (Bundle.d_ne_bot.mp (by rw [hz]; exact EReal.zero_ne_bot)),
      Bundle.d_top, (h.phase.tape.neutral hw).deg, hz, EReal.coe_zero,
      zero_mul, zero_mul, add_zero]
  refine ⟨?_, fun t => ?_⟩
  · rw [Settled, Degree.Paid, hd]
    exact EReal.zero_ne_bot
  · rw [score, Degree.gain, hd, EReal.toReal_zero, e, Sb.rk_tensor, Sb.rk_top, hk]
    rw [show (len R.G (S.t.T w).gen) = w from h.rankT hw]
    ring

namespace Live

variable (h : Live A B)
include h

private theorem passive {z : C.Cutᵒᵈ} (hz : C.Clear z.ofDual) (t : ℝ) :
    flash A (B ⊓ S.draw C A z) - t * rk z ≤ strike C.rank (S.kappa C B) t := by
  let Y := B ⊓ S.draw C A z
  have eq {w} (hw : A.mass < w) : Y w = B w ⊓ S.st C w z := by
    rw [show Y w = B w ⊓ (S.slot C w A ⊓ S.st C w z) from rfl,
      ← inf_assoc, inf_eq_left.mpr (h.read.le_slot hw)]
  have k : Live A Y := by
    obtain ⟨w,hw⟩ := exists_gt A.mass
    apply h.live h.coef h.regular (h.read_inf h.read (h.draw ..)) hw
    change Settled (Y w)
    rw [eq hw]
    exact (h.paid hw).inf (h.static hz (A.mass_nonneg.trans hw.le)).1
  have hk : -flash A B + t*C.rank + (t*C.rank - t*rk z) ≤
      fluence (S.kappa C B) t + (-flash A Y + t*C.rank) := by
    apply le_of_tendsto_of_tendsto ((h.score_limit t).add_const _)
      ((h.germ.tendsto_cap t).add (k.score_limit t))
    filter_upwards [eventually_gt_atTop A.mass] with w hw
    have hw' := A.mass_nonneg.trans_lt hw
    obtain ⟨hp,hp'⟩ := h.static hz hw'.le
    rw [← add_div, eq hw,
      ← mul_div_cancel_left₀ (t*C.rank - t*rk z) hw'.ne', ← hp', ← add_div]
    exact div_le_div_of_nonneg_right (compare B (h.paid hw) hp le_sup_left t) hw'.le
  rw [h.front.strike_eq]
  unfold flash at *
  linarith only [hk]

theorem test (z : ℝ → C.Cutᵒᵈ) (hanti : Antitone z) (hz : ∀ t, C.Clear (z t).ofDual)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ t in a..b, flash A (B ⊓ S.draw C A (z t)) - t * rk (z t)) +
      a * flash A B - C.rank * a^2 / 2 ≤ S.potential C B := by
  refine h.front.second_lower ha hb ?_ (fun t => h.passive (hz t) t)
  have hz₁ : Antitone (fun t => flash A (B ⊓ S.draw C A (z t))) := by
    intro s t ht
    obtain ⟨w,hw⟩ := exists_gt A.mass
    apply h.flash_mono (h.read_inf h.read (h.draw ..)) (h.read_inf h.read (h.draw ..)) hw
    refine inf_le_inf le_rfl (inf_le_inf le_rfl ?_)
    exact (tLeft _).sub_mono (hanti ht)
  have hz₂ : Antitone (fun t => rk (z t)) := fun _ _ ht => rk_mono (hanti ht)
  exact hz₁.intervalIntegrable.sub (hz₂.intervalIntegrable.continuousOn_mul continuousOn_id)

theorem potential_nonneg : 0 ≤ S.potential C B :=
  h.front.second_nonneg

theorem potential_zero (hm : flash A B = 0) :
    S.potential C B = 0 := by
  change second C.rank (S.kappa C B) = 0
  rw [h.front.second_eq le_rfl]
  trans ∫ _ in 0..A.moment, (0:ℝ)
  swap; · rw [intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le A.moment_nonneg]
  intro t ht
  refine le_antisymm ((h.front.strike_anti ht.1).trans ?_) (h.front.strike_nonneg _)
  unfold flash at hm
  rw [h.front.strike_eq, h.front.fluence_early le_rfl, hm, mul_zero, sub_zero, add_zero]

end Live

namespace Watch

variable (h : Watch P A B L) {Y : S.Ink C}
include h

/-- Exit when the kernel already includes a second sibling Y:
the residue still contains Y and the original reaction, and
we can count this union on all masks. -/
private theorem upgrade (k : Active P L Y) (t : ℝ) :
    S.Under C L (residue (B ⊔ Y) L t) (A + L).mass (S.occ C L (S.react C B L t ⊔ Y)) where
  le_slot _ := inf_le_right
  rad hp hv hw :=
    le_inf ((S.rad_mono _ _ _ _ inf_le_left).trans ((h.adjoin k).rad_rise hp hv hw t))
      (h.rad_le_slot hp ((A + L).mass_nonneg.trans hv.le) hw inf_le_right)
  rank hw _ hs := by
    obtain ⟨ha,hl⟩ := pair_width hw
    rw [← h.rk_mask ((h.read_react t).sup k.read) hl hs, Pi.sup_apply]
    exact rk_mono (inf_le_inf
      (sup_le ((h.le_residue t (max_lt ha hl)).trans
        (inf_le_inf (rise_mono le_sup_left _) le_rfl))
        (le_inf (le_sup_right.trans (le_rise ..)) (k.read.le_slot hl))) le_rfl)

private theorem charged (t : ℝ) (ht : 0 ≤ t) (Y : S.Ink C) (hw : L.mass < w) :
    S.ht C w (residue (B ⊔ Y) L t w) ≤
      ↑(w * (t * C.rank) + cap (plus B L) w t - cap (B ⊔ Y) w t -
        score (S.fill C L w) t) := by
  have hx := rise_paid (B ⊔ Y) w t
  have hy : Settled (S.fill C L w) := h.settled hw
  have hc := compare (plus B L) hx hy (sup_le_sup (le_sup_left.trans (le_rise ..)) le_rfl) t
  have hu : score (S.rise C (B ⊔ Y) t w) t = cap (B ⊔ Y) w t := by
    change (S.ET C w).degree.gain t (level (B ⊔ Y) w t) = _
    rw [level_eq, Degree.gain_course]
    rfl
  let x := S.rise C (B ⊔ Y) t w ⊓ S.fill C L w
  rw [hu, show score x t = _ from gain_eq x t] at hc
  have hr : rk x.ofDual ≤ w * C.rank :=
    (rk_mono le_top).trans_eq (h.rk_top C (L.mass_nonneg.trans hw.le))
  rw [residue, Pi.inf_apply, ← (hx.inf hy).coe, EReal.coe_le_coe_iff]
  change price x ≤ _
  linarith only [hc, mul_le_mul_of_nonneg_left hr ht]

private theorem compare_premium (k : Active P L Y) (t : ℝ) (ht : 0 ≤ t) :
    fluence (S.kappa C (B ⊔ Y)) t + flash L (S.react C B L t ⊔ Y) ≤
      fluence (S.kappa C (plus B L)) t + C.rank * L.moment := by
  have hu := h.upgrade k t
  have hn : Tendsto (fun w => w * (t * C.rank) / w) atTop (𝓝 (t * C.rank)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    rw [mul_div_cancel_left₀ _ hw.ne']
  have hl := ((hn.add ((h.slide h.payload).tgt.germ.tendsto_cap t)).sub
    ((h.adjoin k).germ.tendsto_cap t)).sub ((h.fill h.coef h.payload.regular).score_limit t)
  rw [h.flash_fill] at hl
  simp_rw [← add_div, ← sub_div] at hl
  obtain ⟨c,-,hc⟩ := h.rate_bound h.coef h.payload.regular hu
    ((eventually_gt_atTop L.mass).mono (fun _ hw => h.charged t ht Y hw)) hl le_rfl
    (fun _ hw => by rw [add_zero]; exact under_mass hu hw)
  unfold flash
  linarith only [hc]

private theorem compare_strike (k : Active P L Y) (t : ℝ) (ht : 0 ≤ t) :
    strike C.rank (S.kappa C (B ⊔ Y)) t ≤
      strike C.rank (S.kappa C B) (t - L.moment) - L.moment * (C.rank - S.kappa C B t) +
        flash L (S.react C B L t ⊓ Y) := by
  have hs := ((h.slide h.payload).shift (t - L.moment)).2
  rw [sub_add_cancel] at hs
  have hp := h.compare_premium k t ht
  rw [hs] at hp
  have hm := h.flash_mod (h.read_react t) k.read
  rw [h.flash_react, shade] at hm
  have hu := h.flash_union h.payload h.read k.read
  rw [(h.adjoin k).front.strike_eq, h.front.strike_eq]
  unfold flash at *
  linarith only [hu,hp,hm]

theorem increment (k : Active P L Y) :
    S.potential C (B ⊔ Y) ≤ S.potential C B +
      (∫ t in (0:ℝ)..A.moment, flash L (S.react C B L t ⊓ Y)) +
      C.rank * L.moment^2 / 2 := by
  obtain ⟨w,hw⟩ := exists_gt L.mass
  refine h.front.second_upper (h.adjoin k).front L.moment_nonneg ?_ ?_ (h.compare_strike k)
  · exact fun _ _ ht => h.flash_mono
      (h.read_inf (h.read_react _) k.read) (h.read_inf (h.read_react _) k.read)
      hw (inf_le_inf (h.antitone hw ht) le_rfl)
  · intro t ht
    refine le_antisymm ((h.flash_mono (h.read_inf (h.read_react t) k.read)
      (h.read_react t) hw inf_le_left).trans ?_) (Profile.moment_nonneg _)
    rw [h.flash_react, shade, h.front.late_rank ht, sub_self, zero_mul]

end Watch
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure
