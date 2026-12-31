module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FarDistance
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Explodes

/-!
# Triangle on untied addresses; sharp radial bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Metric Filter Topology _root_.MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D] [BallGeometry D] [AtInfinity D]

local notation "ofR" => ENNReal.ofReal
local notation "n" => ballDim D

abbrev radius (x : D) := ofR (radial x)

local notation "R" => radius

variable {I : Type}

/-- Edge measures at unit prices. -/
structure RawTriangle (m : I → I → Measure D) : Prop where
  loc (i j) : LocalOn off (m i j)
  diag (i) : m i i = diagonal D
  tri (i j k) : MassTriangle off off off (m i j) (m j k) (m i k)
  rev (i j) (x) : x ∈ off → R x * raw (m j i) x⁻¹ ≤ raw (m i j) x

lemma Edges.Good.rawTriangle {X : Edges D I} (h : X.Good (fun _ => 1)) (u : X.space) :
    RawTriangle (fun i j => X.S i j u) := by
  have a (i j : I) : addresses (fun _ => 1) i j = (off : Set D) := by
    rw [addresses,allowed_one]
    exact inter_eq_self_of_subset_left fun _ hx _ => off_sub hx
  have d (i) : X.S i i u = diagonal D := by simp [h.self,a,diagonal]
  refine ⟨fun i j => by simpa [a] using h.localOn i j u, d,
    fun i j k => by simpa [a] using h.triangle i j k u, ?_⟩
  intro i j x hx
  apply raw_reverse (isOpen_off.mem_nhds hx)
  by_cases ne : i = j
  · subst j; rw [d]; exact diagonal_reverse
  · intro K k s c
    rw [← allowed_one] at s
    exact h.reverse_lower ne u k s

omit [AtInfinity D] in
lemma radial_mul' (x y : D) : R (x*y) = R x * R y := by
  unfold radius
  rw [radial_mul, ENNReal.ofReal_mul (radial_pos _).le]

namespace RawTriangle

variable {m : I → I → Measure D} (h : RawTriangle m)
variable {x y z : D} {i j : I}

local notation "far" => comap (time : D → ℝ) atTop

include h

omit [AtInfinity D] in
lemma flip (i j : I) (hx : x ∈ off) :
    raw (m i j) x = R x * raw (m j i) x⁻¹ := by
  refine le_antisymm (radFlip ?_) (h.rev _ _ _ hx)
  simpa using h.rev j i _ (inv_off hx)

omit [AtInfinity D] in
lemma step (i j k : I) (hx : x ∈ off) (hy : y ∈ off) (hxy : x*y ∈ off) :
    raw (m i k) (x*y) ≤ raw (m i j) x + R x * raw (m j k) y :=
  (h.tri ..).raw_triangle (isOpen_off.mem_nhds hx) (isOpen_off.mem_nhds hy)
    (isOpen_off.mem_nhds hxy)

lemma same (i : I) (hx : x ∈ off) : raw (m i i) x ≤ 1 + R x := by
  have t := h.tri i i i
  rw [h.diag] at t ⊢
  exact diagonal_upper t hx

/-- One finite cost gives the standard upper bound everywhere across the edge.
Use that cost to cross, translating it to high positive time via a diagonal step. -/
lemma upper (hx : x ∈ off) (fin : raw (m i j) x < ⊤)
    (hz : z ∈ off) : raw (m i j) z ≤ 1 + R z := by
  have a (b : D) (hb : b ∈ off) (hbx : b*x ∈ off) (hw : (b*x)⁻¹*z ∈ off) :
      raw (m i j) z ≤ (1 + R b + R b * raw (m i j) x) + (R (b*x) + R z) := by
    have e := h.step i j j hbx hw ((mul_inv_cancel_left (b*x) z).symm ▸ hz)
    rw [mul_inv_cancel_left] at e
    refine e.trans (add_le_add
      ((h.step i i j hb hx hbx).trans (add_le_add (h.same i hb) le_rfl))
      ((mul_le_mul_right (h.same j hw) _).trans ?_))
    rw [mul_add,mul_one, ← radial_mul', mul_inv_cancel_left]
  have sx : Tendsto (· * x) far far := by
    rw [tendsto_comap_iff]
    simp only [Function.comp_def,time_mul]
    exact tendsto_atTop_add_const_right _ _ tendsto_comap
  have t : Tendsto R far (𝓝 0) := by simpa using ENNReal.tendsto_ofReal (radial_far (D:=D))
  have t' := (((t.const_add 1).add
    (((ENNReal.continuous_mul_const fin.ne).tendsto _).comp t)).add
      ((t.comp sx).add_const (R z)))
  simp only [add_zero,zero_mul,zero_add] at t'
  refine ge_of_tendsto t' ?_
  filter_upwards [eventually_off,sx.eventually eventually_off,
    ((tendsto_mul_far z⁻¹).comp sx).eventually eventually_off] with b hb hbx hw
  exact a b hb hbx (by simpa using inv_off (show z⁻¹*(b*x) ∈ off from hw))

lemma lower (i j : I) (hx : x ∈ off) : 1 ≤ raw (m i j) x + R x := by
  by_contra! c
  have fin : raw (m i j) x < ⊤ := (le_self_add.trans_lt c).trans ENNReal.one_lt_top
  have fin' : raw (m j i) x⁻¹ < ⊤ := by
    rw [h.flip j i (inv_off hx),inv_inv]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin
  obtain ⟨d,c',d1⟩ := exists_between c
  apply not_far_cheap (D:=D) d1
  have t : Tendsto R far (𝓝 0) := by simpa using ENNReal.tendsto_ofReal (radial_far (D:=D))
  have t' := t.const_add (raw (m i j) x + R x)
  rw [add_zero] at t'
  filter_upwards [t'.eventually (ge_mem_nhds c'), eventually_off,
    (tendsto_mul_far x⁻¹).eventually eventually_off] with b cheap hb hy
  have a := h.step i j i hx hy ((mul_inv_cancel_left x b).symm ▸ hb)
  rw [mul_inv_cancel_left,h.diag] at a
  refine a.trans ((add_le_add le_rfl (mul_le_mul_right (h.upper (inv_off hx) fin' hy) _)).trans ?_)
  rw [mul_add, mul_one, ← radial_mul',mul_inv_cancel_left,← add_assoc]
  exact cheap

lemma lower' (i j : I) (hx : x ∈ off) : R x ≤ raw (m i j) x + 1 := by
  have a := mul_le_mul_right (h.lower j i (inv_off hx)) (R x)
  rw [mul_add, ← h.flip _ _ hx, ← radial_mul', mul_inv_cancel,mul_one] at a
  simpa only [radius, radial_one, ENNReal.ofReal_one] using a

lemma pos (i j : I) (hx : x ∈ off) : 0 < raw (m i j) x := by
  by_contra! g
  have a := h.lower i j hx
  have b := h.lower' i j hx
  rw [nonpos_iff_eq_zero.mp g,zero_add] at a b
  have e := congrArg (· ^ n) (le_antisymm b a)
  simp only [one_pow,radius,← ENNReal.ofReal_pow (radial_pos x).le,radial_pow] at e
  have e' := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_ofReal (scale_pos _).le,ENNReal.toReal_one,scale] at e'
  exact hx (by simpa using e')

lemma low_fin (i j : I) (hx : x ∈ off) : low (m i j) vol x < ∞ := by
  rw [low_raw]
  exact (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (h.pos i j hx).ne')).lt_top

lemma density (i j : I) :
    m i j = (vol.restrict off).withDensity (low (m i j) vol) :=
  (h.loc i j).eq_low isOpen_off (fun _ hx => h.low_fin i j hx)

lemma finite_point (ne : m i j ≠ 0) : ∃ x ∈ off, raw (m i j) x < ⊤ := by
  by_contra! no
  have e : low (m i j) vol =ᵐ[vol.restrict off] 0 := by
    filter_upwards [ae_restrict_mem isOpen_off.measurableSet] with x hx
    simp [low_raw, top_le_iff.mp (no x hx), ENNReal.top_pow (ballDim_ne D)]
  exact ne (by rw [h.density, withDensity_congr_ae e]; simp)

lemma close_set (i : I) {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ E : Set D, MeasurableSet E ∧ 0 < vol E ∧ ∀ x ∈ E, x ∈ off ∧ raw (m i i) x ≤ a := by
  let c := (a ^ n)⁻¹
  have fin : c ≠ ∞ := ENNReal.inv_ne_top.mpr (pow_ne_zero _ ha.ne')
  obtain ⟨E,s,e,eq⟩ := (nullMeasurableSet_le (aemeasurable_const (b:=c))
    ((h.loc i i).low_measurable (ν:=vol) isOpen_off)).exists_measurable_subset_ae_eq
  refine ⟨E ∩ off, e.inter isOpen_off.measurableSet,?_,fun x hx => ⟨hx.2,?_⟩⟩
  · by_contra! no
    have ae : low (m i i) vol ≤ᵐ[vol.restrict off] (fun _ => c) := by
      have z : ∀ᵐ x ∂(vol.restrict off), x ∉ E := by
        rw [ae_iff]
        simp only [not_not,ofPred_mem_eq,Measure.restrict_apply e, nonpos_iff_eq_zero.mp no]
      filter_upwards [eq,z] with x hx nx
      exact le_of_not_ge (show ¬ c ≤ low (m i i) vol x from fun a => nx ((iff_of_eq hx).mpr a))
    obtain ⟨B,b,t,p⟩ := exists_large_ratio (D:=D) zero_lt_one c.toReal
    have sub : B ⊆ off := fun _ hx => (t hx).1.ne'
    apply p.not_ge
    rw [ENNReal.ofReal_toReal fin, ← diagonal_apply sub, ← h.diag i, h.density i i]
    exact (withDensity_mono ae B).trans (by
      rw [withDensity_apply _ b, Measure.restrict_restrict b,inter_eq_self_of_subset_left sub,
        setLIntegral_const])
  · rw [← ENNReal.pow_le_pow_left_iff (ballDim_ne D), ← ENNReal.inv_le_inv, ← low_raw]
    exact s hx.1

/-- Cost tends to zero at identity. -/
lemma near_one (i : I) : Tendsto (raw (m i i)) (𝓝[off] 1) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_bot h).elim,fun a ha => ?_⟩
  have t : Tendsto (fun d : ℝ≥0∞ => d+d) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto (fun d : ℝ≥0∞ => d) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using e.add e
  obtain ⟨d,⟨p,f⟩,lt⟩ := ((show ∀ᶠ d : ℝ≥0∞ in 𝓝[>] 0, 0 < d ∧ d < ⊤ from
    Ioo_mem_nhdsGT ENNReal.zero_lt_top).and (t.eventually (gt_mem_nhds ha))).exists
  obtain ⟨E,e,b,c⟩ := h.close_set i p
  have div := Measure.div_mem_nhds_one_of_haar_pos vol E e b
  have r : Tendsto (fun x : D => d + R x * d) (𝓝 1) (𝓝 (d + d)) := by
    have cont : Continuous (fun x : D => d + R x * d) :=
      continuous_const.add ((ENNReal.continuous_mul_const f.ne).comp
        (ENNReal.continuous_ofReal.comp continuous_radial))
    simpa [radius] using cont.tendsto 1
  filter_upwards [mem_nhdsWithin_of_mem_nhds div,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (r (gt_mem_nhds lt))] with z hz offz j
  obtain ⟨x,hx,y,hy,rfl⟩ := hz
  simp only [div_eq_mul_inv] at offz j ⊢
  have k := h.step i i i (c x hx).1 (inv_off (c y hy).1) offz
  rw [h.flip _ _ (inv_off (c y hy).1),← mul_assoc,← radial_mul',inv_inv] at k
  exact (k.trans (add_le_add (c x hx).2 (mul_le_mul_right (c y hy).2 _))).trans_lt j

end RawTriangle

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
