module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure.Shift

import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests

/-!
# Pressure estimate

We look at exit from the rising cut through a regular payload slot.
An upper bound on pressure uses shift by this slot and the finite
budget for deviation from asymptotic capacity. Against this, an
excess-rank residue in the slot would have to incur excess linear
growth of height by the width law. We conclude exact asymptotic
rank for the reaction and pass to a width-coherent limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure

open ArithmeticIntersections Arith _root_.MeasureTheory Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} [Compatible R]
variable {S : Seat R K} {P : S.Peeler} {C : R.Bundle}
variable {A A' L : Profile K.G} {B B' : S.Ink C}


variable {v w : ℝ} {p q : Nat.Primes}

/-! ### Consequences of the width law -/

omit [Compatible R] in
theorem under_mass {X : S.Ink C} {W : ℝ} {f : Profile K.G} (hu : S.Under C L X W f)
    (hw : W < w) : f.mass ≤ rk (X w) := by
  have k := hu.rank hw MeasurableSet.univ
  rwa [restrict_univ, restrict_univ, inf_eq_left.mpr (hu.le_slot hw)] at k

namespace World

variable (h : World S)
include h

theorem arc (L : Profile K.G) : ∃ q ∈ S.m.retained, Arc K q L :=
  (h.frequently_retained.and_eventually (eventually_arc K L)).exists

variable (hc : C.Neutral) (hl : K.Regular L)
variable {X : S.Ink C} {W : ℝ} {f : Profile K.G} (hu : S.Under C L X W f)
include hc hl hu

theorem radix_loss (hq : q ∈ S.m.retained) (ha : Arc K q L)
    (hv : L.mass < v) (hw : W < w) (hi : v ≤ w) :
    S.ht C v (S.rad C q v w (X w)) + ↑((w-v)*f.moment) ≤ S.ht C w (X w) := by
  simpa using h.lower C hc hl hq ha hu le_rfl
    (fun _ hh => by rw [add_zero]; exact under_mass hu hh) le_rfl
    (.of_forall fun _ _ => (Real.exp_pos _).le) hv hw hi

/-- A family with the lower masked ranks pays asymptotic rate
at least the corresponding moment against any upper comparator;
more if there is uniform excess rank. -/
theorem rate_bound {g : ℝ → ℝ} {d : ℝ}
    (hub : ∀ᶠ w in atTop, S.ht C w (X w) ≤ ↑(g w))
    (lim : Tendsto (fun w => g w / w) atTop (𝓝 d))
    {r : ℝ} (hr : 0 ≤ r) (he : ∀ w, W < w → f.mass + r ≤ rk (X w)) :
    ∃ c : ℝ, 0 < c ∧ f.moment + c * r ≤ d := by
  obtain ⟨q,hq,ha⟩ := h.arc L
  obtain ⟨a,b,hba,hb⟩ := ha
  refine ⟨Real.exp a, Real.exp_pos _, ?_⟩
  obtain ⟨v,hv⟩ := exists_gt L.mass
  let m := f.moment + Real.exp a * r
  have ht : Tendsto (fun w => (w-v)*m / w) atTop (𝓝 m) := by
    have k := (tendsto_const_nhds (x := v*m) |>.div_atTop tendsto_id).const_sub m
    rw [sub_zero] at k
    apply k.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    rw [sub_mul, sub_div, mul_div_cancel_left₀ _ hw.ne', id_eq]
  apply le_of_tendsto_of_tendsto ht lim
  filter_upwards [hub, eventually_ge_atTop v, eventually_gt_atTop W] with w hg hi hw
  have hv' := L.mass_nonneg.trans hv.le
  refine div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp ?_) (hv'.trans hi)
  exact (le_add_of_nonneg_left (h.ht_nonneg hc hv' _)).trans
    ((h.lower C hc hl hq ⟨a,b,hba,hb⟩ hu hr he (Real.exp_pos a).le
      (hb.mono fun _ hh hz => Real.exp_le_exp.mpr (hh hz).1) hv hw hi).trans hg)

theorem rigid {g : ℝ → ℝ} (hW : L.mass ≤ W)
    (hub : ∀ᶠ w in atTop, S.ht C w (X w) ≤ ↑(g w))
    (lim : Tendsto (fun w => g w / w) atTop (𝓝 f.moment)) :
    Tendsto (fun w => rk (X w)) atTop (𝓝 f.mass) := by
  refine tendsto_order.mpr ⟨fun _ ha => (eventually_gt_atTop W).mono fun _ hw =>
    ha.trans_le (under_mass hu hw), fun b hb => ?_⟩
  obtain ⟨v,hv,hlt⟩ : ∃ v, W < v ∧ rk (X v) < b := by
    by_contra! hk
    obtain ⟨c,hc',hd⟩ := h.rate_bound hc hl hu hub lim (sub_pos.mpr hb).le
      (fun w hw => by rw [add_sub_cancel]; exact hk w hw)
    exact (lt_add_of_pos_right _ (mul_pos hc' (sub_pos.mpr hb))).not_ge hd
  obtain ⟨p,hp⟩ := h.usable
  filter_upwards [eventually_ge_atTop v] with w hw
  rw [← h.rk_rad _ hp (hW.trans hv.le) hw (hu.le_slot (hv.trans_le hw))]
  exact (rk_mono (hu.rad hp hv hw)).trans_lt hlt

end World

/-! ### Watching an exit -/

structure Watch (P : S.Peeler) (A : Profile K.G) (B : S.Ink C)
    (L : Profile K.G) : Prop extends Active P A B where
  payload : Payload K A L

theorem Active.watch (h : Active P A B) (hl : Payload K A L) : Watch P A B L :=
  ⟨h,hl⟩

/-- Exit residue and accompanying clash. -/
abbrev residue (B : S.Ink C) (L : Profile K.G) (t : ℝ) : S.Ink C :=
  S.rise C B t ⊓ S.fill C L

abbrev noise (B : S.Ink C) (L : Profile K.G) (t w : ℝ) : EReal :=
  S.clash C w (S.rise C B t w) (S.slot C w L)

/-- Predicted limiting occupation. -/
def image (B : S.Ink C) (L : Profile K.G) (t : ℝ) : Profile K.G :=
  (shade B t).toNNReal • L

/-- Base allowance for pressure on the interval [0, A.moment]. -/
def allowance (A : Profile K.G) (B : S.Ink C) (L : Profile K.G) : ℝ :=
  fee A B + C.rank * ((K.energy L).toReal + A.moment * L.mass)

/-- Extra allowance for times out of range. -/
def overtime (A : Profile K.G) (B : S.Ink C) (L : Profile K.G) (t : ℝ) : ℝ :=
  max (t-A.moment) 0 * ((S.occ C A B).mass + C.rank * L.mass)

/-- Pressure bound including width-lag. -/
def grant (A : Profile K.G) (B : S.Ink C) (L : Profile K.G) (t w : ℝ) : ℝ :=
  allowance A B L + overtime A B L t + L.moment * lag B w t

namespace Watch

variable (h : Watch P A B L)
include h

theorem image_apply (t : ℝ) (z : K.Z) : image B L t z = shade B t * L z := by
  rw [image, Profile.smul_apply, Real.coe_toNNReal _ (h.shade_nonneg t)]

theorem image_mass (t : ℝ) : (image B L t).mass = shade B t * L.mass := by
  rw [image, Profile.mass_smul, Real.coe_toNNReal _ (h.shade_nonneg t)]

theorem image_moment (t : ℝ) : (image B L t).moment = shade B t * L.moment := by
  rw [image, Profile.moment_smul, Real.coe_toNNReal _ (h.shade_nonneg t)]

theorem allowance_nonneg : 0 ≤ allowance A B L :=
  add_nonneg h.fee_nonneg (mul_nonneg (R.rank_nonneg _) (add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg A.moment_nonneg L.mass_nonneg)))

omit [Compatible R] h in
theorem grant_eq {t} (ht : t ≤ A.moment) (w : ℝ) :
    grant A B L t w = allowance A B L + L.moment * lag B w t := by
  rw [grant, overtime, max_eq_right (sub_nonpos.mpr ht), zero_mul, add_zero]

theorem settled (hw : L.mass < w) : Settled (S.slot C w L) :=
  h.slot_paid h.coef h.payload.regular hw

theorem noise_nonneg (hw : L.mass < w) (t : ℝ) : 0 ≤ noise B L t w := by
  rw [noise, (rise_paid B w t).clash (h.settled hw), EReal.coe_nonneg]
  linarith only [(rise_paid B w t).submod (h.settled hw)]

theorem under (t : ℝ) :
    S.Under C L (residue B L t) (max A.mass L.mass) (image B L t) where
  le_slot _ := inf_le_right
  rad hp hv hw := by
    rw [max_lt_iff] at hv
    exact le_inf ((S.rad_mono _ _ _ _ inf_le_left).trans (h.rad_rise hp hv.1 hw t))
      (h.rad_le_slot hp (L.mass_nonneg.trans hv.2.le) hw inf_le_right)
  rank hw _ hs := by
    rw [max_lt_iff] at hw
    have k := (h.steady t).exit_lower hw.1 ((mass_le (restrict_le L hs)).trans hw.2.le)
    rw [residue, Pi.inf_apply, fill, inf_assoc,
      inf_eq_right.mpr (h.slot_mono _ (L.mass_nonneg.trans hw.2.le) (restrict_le ..)),
      image, restrict_smul, Profile.mass_smul, Real.coe_toNNReal _ (h.shade_nonneg t), mul_comm]
    exact k

/-! ### Bounding cost by shifted comparison -/

theorem test_shift (hw : (A+L).mass < w) {x : S.Ecut C w}
    (hx : Settled x) (hb : B w ≤ x) (hl : S.slot C w L ≤ x)
    (t : ℝ) (ht : 0 ≤ t + L.moment) :
    (t + L.moment) * rk x.ofDual - w * fluence (S.kappa C B) t ≤ price x := by
  have g := h.slide h.payload
  rw [← (g.shift t).2]
  exact (sub_le_sub le_rfl (g.tgt.germ.cap_le hw ht)).trans
    (price_test _ _ hx (sup_le hb hl) _)

private theorem bound_join (hw : (A+L).mass < w) (t : ℝ) :
    (t + L.moment) * (count B w t - S.kappa C B t * L.mass) -
      w * fluence (S.kappa C B) t ≤ price (S.rise C B t w ⊔ S.slot C w L) := by
  obtain ⟨hb,hl⟩ := pair_width hw
  have hw₀ := A.mass_nonneg.trans hb.le
  rcases le_total t 0 with ht|ht
  · rw [h.count_early h.coef hw₀ _ ht, h.front.fluence_early ht, h.front.origin ht,
      zero_mul, sub_zero, mul_zero, mul_zero, sub_zero]
    exact h.price_nonneg h.coef hw₀ _
  have ht' := add_nonneg ht L.moment_nonneg
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left ?_ ht') le_rfl)
    (h.test_shift hw ((rise_paid B w t).sup (h.settled hl))
      ((le_rise ..).trans le_sup_left) le_sup_right t ht')
  have k := (h.steady t).exit hb L
  rw [rate_rise, gap_eq, sup_comm] at k
  rw [count, level, h.rk_kernel hw₀, h.rk_kernel hw₀]
  linarith only [k]

private theorem rent (t : ℝ) :
    t * S.kappa C B t * L.mass ≤ (A.moment + max (t-A.moment) 0) * C.rank * L.mass :=
  mul_le_mul_of_nonneg_right (mul_le_mul
    (sub_le_iff_le_add'.mp (le_max_left ..)) (h.front.rank_le t)
    (h.front.rank_nonneg t) (add_nonneg A.moment_nonneg (le_max_right ..))) L.mass_nonneg

/-- Pressure: the residue price plus noise clash fits the grant,
after removing the linear width cost of the predicted occupation. -/
theorem pressure (hw : (A+L).mass < w) (t : ℝ) :
    S.ht C w (residue B L t w) + noise B L t w ≤
      ↑(grant A B L t w + (w - L.mass)*(image B L t).moment) := by
  obtain ⟨hb,hl⟩ := pair_width hw
  rw [residue, Pi.inf_apply, fill, ← ((rise_paid B w t).inf (h.settled hl)).coe,
    noise, (rise_paid B w t).clash (h.settled hl), ← EReal.coe_add, EReal.coe_le_coe_iff,
    price_rise, h.price_slot h.coef h.payload.regular hl, h.image_moment, shade,
    grant, allowance, overtime, lag]
  linarith only [h.bound_join hw t, h.loss_bound hb t, h.rent t]

theorem residue_limit (t : ℝ) :
    Tendsto (fun w => rk (residue B L t w)) atTop (𝓝 (image B L t).mass) := by
  let m := (image B L t).moment
  apply h.rigid (g := fun w => grant A B L t w + (w - L.mass)*m)
    h.coef h.payload.regular (h.under t) (le_max_right ..)
  · filter_upwards [eventually_gt_atTop (A+L).mass] with w hw
    exact (le_add_of_nonneg_right (h.noise_nonneg (pair_width hw).2 t)).trans (h.pressure hw t)
  · have g : Tendsto (fun w => grant A B L t w / w) atTop (𝓝 0) := by
      simp_rw [grant, add_div (allowance A B L + _), mul_div_assoc]
      rw [show (0:ℝ) = 0 + L.moment * 0 by ring]
      exact (tendsto_const_nhds.div_atTop tendsto_id).add ((h.lag_tendsto t).const_mul _)
    have k := g.add ((tendsto_const_nhds (x := L.mass*m) |>.div_atTop tendsto_id).const_sub m)
    rw [sub_zero, zero_add] at k
    apply k.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    rw [add_div, sub_mul, sub_div, mul_div_cancel_left₀ _ hw.ne', id_eq]

/-! ### Width-coherent limit -/

open scoped RankMetric

private theorem choose_limit (t : ℝ) (hv : L.mass < v) (hp : p ∈ S.t.uses) :
    ∃ z, Tendsto (fun w => S.rad C p v w (residue B L t w)) atTop (𝓝 z) := by
  obtain ⟨a,ha⟩ := exists_gt (max v A.mass)
  rw [max_lt_iff] at ha
  let g w := S.rad C p v w (residue B L t w)
  have hm : Antitone (fun w => g (max a w)) := by
    intro w w' hw
    have hi := le_max_left a w
    have jk := max_le_max (le_refl a) hw
    change g _ ≤ g _
    rw [show g (max a w') = _ from
      (h.rad_trans hp (L.mass_nonneg.trans hv.le) (ha.1.le.trans hi) jk _).symm]
    exact S.rad_mono _ _ _ _ ((h.under t).rad hp
      ((max_lt ha.2 (hv.trans ha.1)).trans_le hi) jk)
  refine ⟨_, (tendsto_atTop_ciInf hm (OrderBot.bddBelow _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with w hw
  rw [max_eq_right hw]

/-- Any two radices give the same limit. Indeed their results
always share a piece of the limiting rank, using the commuting
square with a fourth (also growing) width. -/
private theorem near (t : ℝ) (hv : L.mass < v) (hp : p ∈ S.t.uses) (hq : q ∈ S.t.uses) :
    Tendsto (fun w => dist (S.rad C p v w (residue B L t w))
      (S.rad C q v w (residue B L t w))) atTop (𝓝 0) := by
  have hl := ((h.residue_limit t).sub_const (image B L t).mass).const_mul (2:ℝ)
  rw [sub_self, mul_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [eventually_ge_atTop v, eventually_gt_atTop (max A.mass L.mass)]
    with w hw hw'
  let u := w+w-v
  have hi : w ≤ u := by unfold u; linarith
  have hu := hw'.trans_le hi
  have k := h.under t
  let x := residue B L t u
  have hy := k.rad hq hw' hi
  have hr : (image B L t).mass ≤ rk
      (S.rad C p v w (residue B L t w) ⊓ S.rad C q v w (residue B L t w)) := by
    have h₂ : (image B L t).mass ≤ rk (S.rad C p v w (S.rad C q w u x)) := by
      rw [h.rk_rad _ hp hv.le hw (hy.trans (k.le_slot hw')),
        h.rk_rad _ hq (hv.le.trans hw) hi (k.le_slot hu)]
      exact under_mass k hu
    refine h₂.trans (rk_mono (le_inf (S.rad_mono _ _ _ _ hy) ?_))
    rw [h.rad_square hp hq (L.mass_nonneg.trans hv.le) hw hw (by unfold u; ring)]
    exact S.rad_mono _ _ _ _ (k.rad hp hw' hi)
  rw [dist_eq_rdist, rdist, gap, gap, h.rk_rad _ hp hv.le hw (k.le_slot hw'),
    h.rk_rad _ hq hv.le hw (k.le_slot hw'), inf_comm (S.rad _ q _ _ _)]
  linarith only [hr]

theorem converges (t : ℝ) (hv : L.mass < v) (hp : p ∈ S.t.uses) :
    Tendsto (fun w => S.rad C p v w (residue B L t w)) atTop (𝓝 (S.react C B L t v)) := by
  obtain ⟨z,hz⟩ := h.choose_limit t hv hp
  have k : S.react C B L t v = z := by
    rw [react, dite_eq_left h.usable]
    exact (hz.congr_dist (h.near t hv hp h.usable.choose_spec)).limUnder_eq
  exact k.symm ▸ hz

theorem rank_react (t : ℝ) (hv : L.mass < v) :
    rk (S.react C B L t v) = (image B L t).mass := by
  obtain ⟨p,hp⟩ := h.usable
  apply tendsto_nhds_unique_of_eventuallyEq
    ((continuous_rk.tendsto _).comp (h.converges t hv hp)) (h.residue_limit t)
  filter_upwards [eventually_ge_atTop v] with w hw
  exact h.rk_rad _ hp hv.le hw inf_le_right

theorem le_residue (t : ℝ) (hv : max A.mass L.mass < v) :
    S.react C B L t v ≤ residue B L t v := by
  obtain ⟨p,hp⟩ := h.usable
  exact le_of_tendsto (h.converges t (max_lt_iff.mp hv).2 hp)
    ((eventually_ge_atTop v).mono fun _ hw => (h.under t).rad hp hv hw)

theorem vanish (t : ℝ) :
    Tendsto (fun w => gap (residue B L t w) (S.react C B L t w)) atTop (𝓝 0) := by
  have hl := (h.residue_limit t).sub_const (image B L t).mass
  rw [sub_self] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (max A.mass L.mass)] with w hw
  rw [gap, inf_eq_right.mpr (h.le_residue t hw), h.rank_react t (max_lt_iff.mp hw).2]

theorem antitone (hv : L.mass < v) : Antitone (fun t => S.react C B L t v) := by
  intro s t ht
  obtain ⟨p,hp⟩ := h.usable
  exact le_of_tendsto_of_tendsto (h.converges t hv hp) (h.converges s hv hp)
    (.of_forall fun w => S.rad_mono _ _ _ _ (inf_le_inf (rise_anti B w ht) le_rfl))

theorem restrict {H} (hh : Payload K A H) (hk : H.toFun ≤ᵐ[K.κ] L.toFun) (t : ℝ)
    (hv : L.mass < v) :
    S.react C B H t v = S.react C B L t v ⊓ S.slot C v H := by
  obtain ⟨p,hp⟩ := h.usable
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.watch hh).converges t ((mass_le hk).trans_lt hv) hp)
    ((h.converges t hv hp).inf_nhds tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop v] with w hw
  have hv₀ := L.mass_nonneg.trans hv.le
  have hl := h.slot_mono C (hv₀.trans hw) hk
  simp only [residue, Pi.inf_apply, fill]
  rw [← h.rad_slot _ hp hv₀ hw, ← h.rad_inf hp hv.le hw inf_le_right hl,
    inf_assoc, inf_eq_right.mpr hl]

private theorem mask (t : ℝ) (hv : L.mass < v) {s : Set K.Z} (hs : MeasurableSet s) :
    ((image B L t).restrict hs).mass ≤ rk (S.react C B L t v ⊓ S.slot C v (L.restrict hs)) := by
  obtain ⟨p,hp⟩ := h.usable
  apply ge_of_tendsto ((continuous_rk.tendsto _).comp
    ((h.converges t hv hp).inf_nhds tendsto_const_nhds))
  filter_upwards [eventually_ge_atTop v, eventually_gt_atTop (max A.mass L.mass)]
    with w hw hw'
  have hk := (h.under t).le_slot hw'
  rw [Function.comp_apply, ← h.rad_mask hp hv.le hw hk hs,
    h.rk_rad _ hp hv.le hw (inf_le_left.trans hk)]
  exact (h.under t).rank hw' hs

private theorem split (t : ℝ) (hv : L.mass < v) {s : Set K.Z} (hs : MeasurableSet s) :
    let x := S.react C B L t v
    let a := x ⊓ S.slot C v (L.restrict hs)
    let b := x ⊓ S.slot C v (L.restrict hs.compl)
    a ⊔ b = x ∧ rk a = ((image B L t).restrict hs).mass := by
  intro x a b
  let f := image B L t
  have hr : (f.restrict hs).mass + (f.restrict hs.compl).mass = rk x := by
    rw [h.rank_react t hv, Profile.mass_restrict, Profile.mass_restrict]
    exact integral_add_compl hs f.integrable
  have hi : Disjoint a b := (h.slot_mask_disjoint hv.le hs).mono inf_le_right inf_le_right
  have he := rk_sup_add_rk_inf a b
  rw [hi.eq_bot, rk_bot, add_zero] at he
  have ha : (f.restrict hs).mass ≤ rk a := h.mask t hv hs
  have hb : (f.restrict hs.compl).mass ≤ rk b := h.mask t hv hs.compl
  have hm : a ⊔ b ≤ x := sup_le inf_le_left inf_le_left
  refine ⟨eq_of_le_of_rk_ge hm (hr.ge.trans ((add_le_add ha hb).trans_eq he.symm)), ?_⟩
  change rk a = (f.restrict hs).mass
  linarith only [hr, he, ha, hb, rk_mono hm]

theorem read_react (t : ℝ) : S.Read C L (S.react C B L t) where
  le_slot hv := by
    obtain ⟨p,hp⟩ := h.usable
    apply le_of_tendsto (h.converges t hv hp)
    filter_upwards [eventually_ge_atTop _] with w hw
    exact h.rad_le_slot hp (L.mass_nonneg.trans hv.le) hw inf_le_right
  rad {p v w} hp hv hw := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((continuous_rad ..).tendsto _).comp (h.converges t (hv.trans_le hw) hp))
      (h.converges t hv hp) ?_
    filter_upwards [eventually_ge_atTop w] with u hu
    exact h.rad_trans hp (L.mass_nonneg.trans hv.le) hw hu _
  split hv _ hs := (h.split t hv hs).1

theorem profile (t : ℝ) :
    (S.occ C L (S.react C B L t)).toFun =ᵐ[K.κ] (image B L t).toFun := by
  obtain ⟨w,hw⟩ := exists_gt L.mass
  exact ae_eq_of_masks (fun hs => (h.rk_mask (h.read_react t) hw hs).symm.trans
    (h.split t hw hs).2)

theorem flash_react (t : ℝ) :
    flash L (S.react C B L t) = shade B t * L.moment :=
  (moment_eq (h.profile t)).trans (h.image_moment t)

theorem rel (F : Profile K.G) (t : ℝ) :
    P.Rel F (S.react C B L t) (S.react C B L t) := by
  have hs : P.Rel F (S.fill C L) (S.fill C L) := by
    refine h.calculus.mono (h.calculus.slot F L C) ?_ (.of_forall fun _ => le_rfl)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with w hw using h.slot_mono _ hw (sum_right F L)
  have hr : P.Rel F (residue B L t) (residue B L t) :=
    h.calculus.inf ((h.steady t).rel F) hs
  apply h.calculus.approx
  intro ε he
  refine ⟨_,_,hr,?_⟩
  filter_upwards [eventually_gt_atTop (max A.mass L.mass),
    (h.vanish t).eventually (ge_mem_nhds he)] with w hw hε
  exact ⟨(gap_eq_zero.mpr (h.le_residue t hw)).le.trans he.le, hε⟩

end Watch

open scoped RankMetric

/-- Exact shift of the reaction. The overlap rank computation
and exit bound force the two residues to share the limiting mass,
even before taking the limit. -/
theorem Slide.react {F} (h : Slide P A B A' B' F)
    (hl : Payload K A L) (hl' : Payload K A' L) (t : ℝ) (hv : L.mass < v) :
    S.react C B' L (t + F.moment) v = S.react C B L t v := by
  obtain ⟨p,hp⟩ := h.src.usable
  have o := h.src.watch hl
  have n := h.tgt.watch hl'
  have hi : (image B L t).mass ≤ rk (S.react C B L t v ⊓ S.react C B' L (t + F.moment) v) := by
    apply ge_of_tendsto ((continuous_rk.tendsto _).comp
      ((o.converges t hv hp).inf_nhds (n.converges _ hv hp)))
    filter_upwards [eventually_ge_atTop v, eventually_gt_atTop (max A.mass A'.mass)]
      with w hw hw'
    have k := ((o.steady t).inf (n.steady (t+F.moment))).exit_lower hw' (hv.le.trans hw)
    rw [Pi.inf_apply, h.rate_inf] at k
    rw [Function.comp_apply]
    simp only [residue, Pi.inf_apply, fill]
    rw [← o.rad_inf hp hv.le hw inf_le_right inf_le_right,
      inf_inf_inf_comm, inf_idem, o.rk_rad _ hp hv.le hw inf_le_right,
      o.image_mass, mul_comm]
    exact k
  have he := hi
  rw [← o.rank_react t hv] at hi
  rw [o.image_mass, shade, ← (h.shift t).1,
    ← shade, ← n.image_mass, ← n.rank_react _ hv] at he
  exact (eq_of_le_of_rk_ge inf_le_right he).symm.trans (eq_of_le_of_rk_ge inf_le_left hi)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure
