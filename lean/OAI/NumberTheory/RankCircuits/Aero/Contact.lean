module
public import Mathlib.Analysis.Convex.Continuous

public import OAI.NumberTheory.RankCircuits.Aero.Decode
public import OAI.NumberTheory.RankCircuits.Aero.Strict
public import OAI.NumberTheory.RankCircuits.Aero.Moving

/-! # Extending to zero-size -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


/-- Interior continuity suffices to justify the boundary convention for
positive sizes. -/
lemma swell_limit {f : Config S K α → ℝ}
    (hc : ∀ ⦃x y z⦄, Interior x → Interior y → ∀ ⦃t⦄, t ∈ Set.Icc 0 1 →
      Mix t x y z → f z ≤ (1-t)*f x + t*f y)
    {x} (hx : Interior x) :
    Tendsto (fun r => f (swell r x)) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨a,b,h0,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hx.nhds
  have hv : ConvexOn ℝ (Set.Ioo a b) (fun r => f (swell r x)) := by
    refine ⟨convex_Ioo .., ?_⟩
    intro r hr s hs' u t hu ht e
    obtain rfl : u = 1-t := eq_sub_of_add_eq e
    exact hc (hs hr) (hs hs') ⟨ht,sub_nonneg.mp hu⟩ (swell_mix (.refl _) r s)
  simpa using ((hv.continuousOn isOpen_Ioo).continuousAt (Ioo_mem_nhds h0.1 h0.2)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi _))


lemma shift_mix (x : Config S K α) (t r s) :
    Mix t (shift r x) (shift s x) (shift ((1-t)*r+t*s) x) := by
  induction x using Config.induction_on with
  | zero => simp; exact .refl _
  | add _ _ a b => simpa using a.add b
  | record p f =>
    simp only [shift_record]
    exact Mix.record _ (by
      unfold Scene.shift
      convert Scene.Mix.horiz p.2 t (p.1+r) (p.1+s) using 2
      ring)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2 <;> ring

lemma shift_constant {f : Config S K α → ℝ} {x : Config S K α}
    (hc : ∀ ⦃x y z⦄, x.Valid → y.Valid → ∀ ⦃t⦄, t ∈ Set.Icc 0 1 →
      Mix t x y z → f z ≤ (1-t)*f x + t*f y)
    (hx : x.Valid) (hb : ∃ C, ∀ r, f (shift r x) ≤ C) (c : ℝ) :
    f (shift c x) = f x := by
  let g r := f (shift r x)
  have h : BddAbove (Set.range g) := hb.imp fun _ h => by rintro _ ⟨r,rfl⟩; exact h r
  have eq (r) : g r = ⨆ s, g s := by
    apply le_antisymm (le_ciSup h _)
    suffices ⨆ s, g s ≤ (g r + (⨆ s, g s)) / 2 by linarith
    apply ciSup_le
    intro s
    have m := shift_mix x (1/2) r (2*s-r)
    rw [show _*r + _ = s by ring] at m
    have he : g s ≤ (1-1/2)*g r + 1/2*g (2*s-r) :=
      hc ((valid_shift _).mpr hx) ((valid_shift _).mpr hx) (by constructor <;> norm_num) m
    linarith [le_ciSup h (2*s-r)]
  simpa [g] using (eq c).trans (eq 0).symm


namespace Inner
variable [Finite α] [Nonempty α]
  (d : Inner K L) (m : Mean (d.Rep S)) {x : Config S K α}

lemma toll_shift (hx : x.Valid) (c) : d.toll m (shift c x) = d.toll m x :=
  shift_constant (fun _ _ _ hx hy _ ht => d.toll_convex ht m hx hy)
    hx (d.toll_shift_le m hx) c

omit [Finite α] [Nonempty α] in
private lemma pop (hx : x.Valid) (h : ¬Interior x) :
    ∃ y b f c, y.Valid ∧ x = y + Config.mask b f c 0 := by
  have bad : ¬Strict x := fun hs => h ⟨hx.sep,hs⟩
  simp only [Strict,not_forall,not_lt] at bad
  obtain ⟨z,hz,hn⟩ := bad
  have e := le_antisymm hn (hx.good _ hz)
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hz
  refine ⟨⟨x.records,t⟩,z.band,z.read,z.center,⟨hx.sep,?_⟩,?_⟩
  · intro w hw
    exact hx.good _ (ht.symm ▸ Multiset.mem_cons_of_mem hw)
  · rw [←e]; ext1 <;> simp [Config.mask,ht, add_comm t]


lemma toll_swell (hx : x.Valid) :
    Tendsto (fun r => d.toll m (swell r x)) (𝓝[>] 0) (𝓝 (d.toll m x)) := by
  induction e : Multiset.card x.sensors using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : Interior x
    · exact swell_limit (fun _ _ _ h g _ ht => d.toll_convex ht m h.valid g.valid) h
    obtain ⟨y,b,f,c,hy,rfl⟩ := pop hx h
    subst n
    rw [d.toll_mask_zero m hy]
    have up := ih _ (by simp [Config.mask]) (hy.record (p:=S.core c) (f:=f)) rfl
    simp only [map_add,swell_record] at up
    have lo := up.sub ((loss_contact (M:=count f) (r:=d.dust f) b).mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at lo
    simp only [map_add,swell_mask,zero_add]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
    · filter_upwards [self_mem_nhdsWithin] with r hr
      apply sub_le_iff_le_add.mpr
      have hd := d.toll_decode m (swell_interior hy hr).valid (z:=⟨b,f,c-r,r⟩)
        (le_of_lt (Set.mem_Ioi.mp hr))
      simpa [Sensor.plus] using! hd
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa [Sensor.plus] using d.toll_encode m (swell_interior hy hr).valid (z:=⟨b,f,c-r,r⟩)
        (le_of_lt (Set.mem_Ioi.mp hr))


private lemma raw_zero_scale (x : Config S K α) (i : d.State S) :
    d.raw i (scale 0 x) ≤ stamp _ (0 : S.Site) id := by
  induction x using Config.induction_on with
  | zero => rw [map_zero,map_zero]; exact (stock_stamp ..).pos
  | add _ _ a b => rw [map_add,map_add]; exact (stock_stamp ..).combine a b
  | record =>
    rw [scale_record,Scene.zero_smul_site,raw_record]
    exact stamp_mono _ (fun _ _ => congrArg _)
  | mask =>
    rw [scale_mask,zero_mul,zero_mul,raw_sensor]
    exact (d.lens_le i le_rfl).trans (by
      simp [Sensor.plus]
      exact stamp_mono _ (fun _ _ => congrArg _))

lemma toll_zero_scale (hx : x.Valid) : d.toll m (scale 0 x) = 0 := by
  have g := hx.scale (d:=0) le_rfl
  apply le_antisymm _ (d.toll_nonneg m g)
  refine (d.quote_spot m g).le (quote_const m _) (fun i => ?_)
  rw [← EReal.coe_le_coe_iff,d.spot_coe g]
  exact (cost_mono (d.raw_zero_scale x i)).trans (by
    rw [cost_stamp,d.width i (by simp),i.price.width_singleton_na,zero_mul])

lemma toll_scale_extend {a : ℝ} (ha : 0 < a)
    (h : ∀ y : Config S K α, Interior y → d.toll m (scale a y) = a*d.toll m y)
    (hx : x.Valid) : d.toll m (scale a x) = a*d.toll m x := by
  have ht : Tendsto (a * ·) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_id'.tendsto 0).const_mul a),
      eventually_mem_nhdsWithin.mono (fun _ hr => mul_pos ha hr)⟩
  apply tendsto_nhds_unique ((d.toll_swell m (hx.scale ha.le)).comp ht)
  refine ((d.toll_swell m hx).const_mul a).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Function.comp_apply,← scale_swell,h _ (swell_interior hx hr)]
