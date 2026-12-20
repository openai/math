module

public import OAI.NumberTheory.RankCircuits.Aero.Return
public import OAI.NumberTheory.RankCircuits.Aero.Ground
public import OAI.NumberTheory.RankCircuits.Aero.Latch
public import OAI.NumberTheory.RankCircuits.Aero.Contact
public import OAI.NumberTheory.RankCircuits.Aero.Sky

/-! # Arch extension -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace AeroCost

open PF
variable [NumberField K] (F : Formula S K) (σ : Arch K)
  [Finite α] [Nonempty α] {x y z : Config S K α}

def pulseU : Ultrafilter ℕ := .of atTop

def breeze : Ultrafilter ℝ := .of (𝓝[>] 0)

def sweep : Ultrafilter (ℝ × ℕ) := breeze.bind fun r => pulseU.map (Prod.mk r)


lemma pulse_pos : ∀ᶠ n in (pulseU : Filter ℕ), 0 < n :=
  Ultrafilter.of_le _ (eventually_gt_atTop 0)

lemma breeze_pos : ∀ᶠ r in (breeze : Filter ℝ), 0 < r :=
  Ultrafilter.of_le _ self_mem_nhdsWithin

lemma sweep_pos : ∀ᶠ t in (sweep : Filter (ℝ × ℕ)), 0 < t.1 ∧ 0 < t.2 :=
  breeze_pos.mono fun _ h => pulse_pos.mono fun _ g => ⟨h,g⟩


lemma swept {f : ℝ → ℕ → ℝ} {g : ℝ → ℝ} {a : ℝ}
    (h : ∀ r, 0 < r → Tendsto (f r) pulseU (𝓝 (g r)))
    (w : Tendsto g (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t : ℝ × ℕ => f t.1 t.2) sweep (𝓝 a) := by
  intro s hs
  obtain ⟨t,sub,ht,ha⟩ := mem_nhds_iff.mp hs
  have p : ∀ᶠ r in (breeze : Filter ℝ), g r ∈ t :=
    w.mono_left (Ultrafilter.of_le _ ) (ht.mem_nhds ha)
  exact (p.and breeze_pos).mono (fun r ⟨hr,h0⟩ =>
    h r h0 (mem_of_superset (ht.mem_nhds hr) sub))

lemma u_limit {ι : Type} {u : Ultrafilter ι} {f g : ι → ℝ} {b : ℝ}
    (hg : Tendsto g u (𝓝 b))
    (h : ∀ᶠ i in (u : Filter ι), 0 ≤ f i ∧ f i ≤ g i) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  have r : ∀ᶠ i in (u : Filter ι), f i ∈ Set.Icc 0 (b+1) := by
    filter_upwards [h,hg.eventually_le_const (lt_add_one b)] with i hi hb using ⟨hi.1, hi.2.trans hb⟩
  obtain ⟨x,_,hx⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc
    (u.map f) (le_principal_iff.mpr r)
  exact tendsto_nhds_limUnder ⟨x,hx⟩


def cold (x : Config S K α) := (Inner.cold F.σ₀).toll F.cold x

def hot (v : FinPlace K) (x : Config S K α) := (Inner.fin v.2).toll (F.hot v) x

def wave (x : Config S K α) :=
  limUnder pulseU fun n => ticket (F.warm σ) σ standard n x

def warm (x : Config S K α) :=
  limUnder sweep fun t : ℝ × ℕ => ticket (F.warm σ) σ standard t.2 (swell t.1 x)


lemma cold_return (hx : Interior x) :
    Tendsto (fun n => ticket F.cold F.σ₀ standard n x) pulseU (𝓝 (cold F x)) :=
  ((Inner.cold F.σ₀).returned standard F.cold hx.valid
    ((Inner.cold F.σ₀).returns_standard rfl hx.2)).mono_left (Ultrafilter.of_le _)

lemma cold_swell (hx : x.Valid) :
    Tendsto (fun r => cold F (swell r x)) (𝓝[>] 0) (𝓝 (cold F x)) :=
  (Inner.cold F.σ₀).toll_swell _ hx


lemma cold_sweep (hx : x.Valid) :
    Tendsto (fun t : ℝ × ℕ => ticket F.cold F.σ₀ standard t.2 (swell t.1 x))
      sweep (𝓝 (cold F x)) :=
  swept (f := fun r n => ticket F.cold F.σ₀ standard n (swell r x))
    (g := fun r => cold F (swell r x)) (fun _ h => cold_return F (swell_interior hx h)) (cold_swell F hx)

lemma hot_sweep (v : FinPlace K) (hx : x.Valid) :
    Tendsto (fun t : ℝ × ℕ => hot F v (swell t.1 x)) sweep (𝓝 (hot F v x)) :=
  swept (f := fun r _ => hot F v (swell r x)) (fun _ _ => tendsto_const_nhds) ((Inner.fin v.2).toll_swell _ hx)


lemma wave_return (hx : Interior x) :
    Tendsto (fun n => ticket (F.warm σ) σ standard n x) pulseU (𝓝 (wave F σ x)) := by
  refine u_limit ((cold_return F hx).add_const (standard.fees.total x)) ?_
  filter_upwards [pulse_pos] with n hn using
    ⟨ticket_nn _ (.arch σ 1 zero_lt_one) _ hn hx.valid, ticket_arch _ hn F hx.valid σ⟩


lemma fee_swell (r : ℝ) :
    standard.fees.total (swell r x) = standard.fees.total x := by
  simp only [Fees.total, swell, Config.map, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.map_map]
  rfl

lemma swell_warm_cap {r : ℝ} (hr : 0 < r) (hn : 0 < n) (hx : x.Valid) :
    ticket (F.warm σ) σ standard n (swell r x) ≤
      ticket F.cold F.σ₀ standard n (swell r x) + standard.fees.total x := by
  simpa only [fee_swell] using ticket_arch standard hn F (swell_interior hx hr).valid σ


lemma warm_sweep (hx : x.Valid) :
    Tendsto (fun t : ℝ × ℕ => ticket (F.warm σ) σ standard t.2 (swell t.1 x))
      sweep (𝓝 (warm F σ x)) := by
  refine u_limit ((cold_sweep F hx).add_const (standard.fees.total x)) ?_
  filter_upwards [sweep_pos] with t h using
    ⟨ticket_nn _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid,
      swell_warm_cap F σ h.1 h.2 hx⟩


lemma wave_convex (hx : Interior x) (hy : Interior y)
    {t} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    wave F σ z ≤ (1-t)*wave F σ x + t*wave F σ y :=
  le_of_tendsto_of_tendsto (wave_return F σ (interior_mix hz ht hx hy))
    (((wave_return F σ hx).const_mul _).add ((wave_return F σ hy).const_mul _))
    (pulse_pos.mono fun _ hn => ticket_convex _ (.arch σ 1 zero_lt_one) _ hn hx hy ht hz)


lemma warm_eq (hx : Interior x) : warm F σ x = wave F σ x :=
  tendsto_nhds_unique (warm_sweep F σ hx.valid)
    (swept (f := fun r n => ticket (F.warm σ) σ standard n (swell r x))
      (fun _ h => wave_return F σ (swell_interior hx.valid h))
      (swell_limit (fun _ _ _ hx hy _ ht => wave_convex F σ hx hy ht) hx))

lemma warm_le (hx : x.Valid) :
    warm F σ x ≤ cold F x + standard.fees.total x :=
  le_of_tendsto_of_tendsto (warm_sweep F σ hx) ((cold_sweep F hx).add_const _)
    (sweep_pos.mono fun _ h => swell_warm_cap F σ h.1 h.2 hx)


lemma hot_le_aux (v : FinPlace K) (hx : Interior x) : hot F v x ≤ cold F x := by
  obtain ⟨r,h⟩ := ((Inner.fin v.2).returns_flat hx.2).exists
  apply le_of_tendsto ((Inner.fin v.2).returned _ (F.hot v) hx.valid h)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (ticket_fin _ hn F hx.valid v).trans
    ((Inner.cold F.σ₀).ticket_upper _ F.cold hn hx.valid)


lemma hot_le (v : FinPlace K) (hx : x.Valid) : hot F v x ≤ cold F x :=
  le_of_tendsto_of_tendsto ((Inner.fin v.2).toll_swell (F.hot v) hx) (cold_swell F hx)
    (eventually_mem_nhdsWithin.mono fun _ hr => hot_le_aux F v (swell_interior hx hr))

lemma product_formula (hx : x.Valid) (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (cold F x - hot F v x) ≤ ∑ σ, (warm F σ x - cold F x) := by
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum s fun v _ => (cold_sweep F hx).sub (hot_sweep F v hx))
    (tendsto_finsetSum Finset.univ fun σ _ => (warm_sweep F σ hx).sub (cold_sweep F hx)) ?_
  filter_upwards [sweep_pos] with t ht
  have h := (swell_interior hx ht.1).valid
  exact (Finset.sum_le_sum (fun v _ => sub_le_sub le_rfl
    ((Inner.fin v.2).ticket_upper standard (F.hot v) ht.2 h))).trans (ticket_pf _ ht.2 F h s)


lemma warm_plain (hx : x.Valid) (hs : x.sensors = 0) :
    warm F σ x = cold F x := by
  have h (τ) : warm F τ x ≤ cold F x := by simpa [Fees.total,hs] using warm_le F τ hx
  have g : ∑ τ, (warm F τ x - cold F x) = 0 :=
    le_antisymm (Finset.sum_nonpos (fun _ _ => sub_nonpos.mpr (h _)))
      (by simpa using product_formula F hx ∅)
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos
    (fun _ _ => sub_nonpos.mpr (h _))).mp g σ (Finset.mem_univ _))


lemma cold_scale (hx : x.Valid) {r : ℝ} (hr : 0 ≤ r) :
    cold F (scale r x) = r * cold F x := by
  rcases hr.eq_or_lt with e|hr
  · subst r
    rw [zero_mul]
    exact (Inner.cold F.σ₀).toll_zero_scale F.cold hx
  refine (Inner.cold F.σ₀).toll_scale_extend F.cold hr (fun y hy => ?_) hx
  exact tendsto_nhds_unique_of_eventuallyEq (cold_return F (hy.scale hr))
    ((cold_return F hy).const_mul r) (pulse_pos.mono fun _ hn => ticket_scale _ hn F hy.valid hr)


lemma warm_nn (hx : x.Valid) : 0 ≤ warm F σ x :=
  ge_of_tendsto (warm_sweep F σ hx) (sweep_pos.mono fun _ h =>
    ticket_nn _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid)


lemma warm_convex (hx : x.Valid) (hy : y.Valid)
    {t} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    warm F σ z ≤ (1-t)*warm F σ x + t*warm F σ y :=
  le_of_tendsto_of_tendsto (warm_sweep F σ (hz.valid ht hx hy))
    (((warm_sweep F σ hx).const_mul _).add ((warm_sweep F σ hy).const_mul _))
    (sweep_pos.mono fun _ h => ticket_convex _ (.arch σ 1 zero_lt_one) _ h.2
      (swell_interior hx h.1) (swell_interior hy h.1) ht (swell_mix' hz _))


lemma warm_shift (hx : x.Valid) (c) : warm F σ (shift c x) = warm F σ x := by
  refine shift_constant (fun _ _ _ hx hy _ ht => warm_convex F σ hx hy ht)
    hx ⟨cold F x + standard.fees.total x, fun r => ?_⟩ c
  refine (warm_le F σ ((valid_shift r).mpr hx)).trans_eq ?_
  exact congrArg₂ _ ((Inner.cold F.σ₀).toll_shift F.cold hx r)
    (by simp [Fees.total,shift])

lemma warm_mono (hx : x.Valid) (hy : y.Good) :
    warm F σ x ≤ warm F σ (x+y) := by
  refine le_of_tendsto_of_tendsto (warm_sweep F σ hx) (warm_sweep F σ (hx.add hy)) ?_
  filter_upwards [sweep_pos] with t h
  rw [map_add]
  exact ticket_mono _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid
    (swell_strict hy h.1).good


lemma warm_free (hx : x.Valid) {p} {f : α → β} (h : x.Holds p f) :
    warm F σ (x + record p f) = warm F σ x := by
  refine tendsto_nhds_unique_of_eventuallyEq (warm_sweep F σ hx.record) (warm_sweep F σ hx) ?_
  filter_upwards [sweep_pos] with t ht
  rw [map_add,swell_record]
  exact ticket_free _ (.arch σ 1 zero_lt_one) _ ht.2 (swell_interior hx ht.1).valid
    ((holds_swell ..).mpr h)


lemma warm_move {p q : S.Site} {d} (h : Scene.Step p q d) {f : α → β}
    (hx : (x + record p f).Valid) :
    warm F σ (x + record q f) ≤ warm F σ (x + record p f) + d * rangeLog f := by
  refine le_of_tendsto_of_tendsto (warm_sweep F σ ((valid_move_record q).mp hx))
    ((warm_sweep F σ hx).add_const _) ?_
  filter_upwards [sweep_pos] with t ht
  have g := (swell_interior hx ht.1).valid
  rw [map_add,swell_record] at g
  rw [map_add,swell_record,map_add,swell_record]
  exact ticket_move _ (.arch σ 1 zero_lt_one) _ ht.2 h g

lemma warm_prod [Finite β] [Nonempty β] {y : Config S K β}
    (hx : x.Valid) (hy : y.Valid) :
    warm F σ (x.prod y) = warm F σ x + warm F σ y := by
  refine tendsto_nhds_unique_of_eventuallyEq (warm_sweep F σ (hx.prod hy))
    ((warm_sweep F σ hx).add (warm_sweep F σ hy)) ?_
  filter_upwards [sweep_pos] with t h
  rw [swell_prod]
  exact ticket_prod _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid
    (swell_interior hy h.1).valid


lemma warm_pull [Finite β] [Nonempty β] (hx : x.Valid) (e : β ≃ α) :
    warm F σ (pull e x) = warm F σ x := by
  refine tendsto_nhds_unique_of_eventuallyEq (warm_sweep F σ (hx.pull e.injective)) (warm_sweep F σ hx) ?_
  filter_upwards [sweep_pos] with t h
  rw [swell_pull]
  exact ticket_pull _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid e


lemma warm_cert {I : Type} [Fintype I] {b : I → Band} {z : I → α → 𝓞 K} {u : α → β}
    {d : ℝ} (hd : 0 < d) (c : Cert b z u σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, warm F σ (cluster S b z s + record (S.core d) u) ≤ Warm.ceiling c s + ε := by
  filter_upwards [eventually_gt_atTop 0, Warm.ticket_cert c (F.warm σ) standard hd hε] with s hs h
  rw [warm_eq _ _ (Warm.interior_cluster hs).record]
  exact le_of_tendsto (wave_return F σ (Warm.interior_cluster hs).record) (pulse_pos.mono h)

lemma warm_held (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ i, B + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    warm F σ (x + sensor z) ≤ warm F σ x + 100 * Real.exp (-B) / z.band.a := by
  refine le_of_tendsto_of_tendsto (warm_sweep F σ (hx.add (good_sensor.mpr hz)))
    ((warm_sweep F σ hx).add_const _) ?_
  filter_upwards [sweep_pos] with t ht
  rw [map_add,swell_sensor]
  exact Warm.ticket_held _ _ _ ht.2 (swell_interior hx ht.1).valid (add_nonneg hz ht.1.le)
    (by rw [holds_swell,inflate_plus]; exact h) hB
    (fun i => (hb i).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right ht.1.le) z.band.pos.le))
