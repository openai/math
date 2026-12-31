module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RawTriangle

/-!
# Continuous extension of the cost including ties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Metric Filter Topology _root_.MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D]
  [BallGeometry D] [AtInfinity D]

@[no_expose]
def costE (m : Measure D) : D → ℝ≥0∞ :=
  dense_off.extend (off.domRestrict (raw m))

variable {A : Type*}

omit [BallGeometry D] [AtInfinity D] in
lemma tendsto_off {F : Filter A} {x : D} {f : A → D}
    (t : Tendsto f F (𝓝 x)) (h : ∀ᶠ a in F, time x < time (f a)) :
    Tendsto f F (𝓝[off] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨t,?_⟩
  by_cases hx : time x = 0
  · filter_upwards [h] with a ha
    exact (hx ▸ ha : 0 < time (f a)).ne'
  · exact t.eventually (isOpen_off.mem_nhds hx)

omit [BallGeometry D] in
lemma right_off (x : D) :
    Tendsto (fun t => shift D t * x) (𝓝[>] 0) (𝓝[off] x) := by
  apply tendsto_off
  · simpa using ((continuous_shift.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const x
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa [time_mul] using ht

omit [AtInfinity D] in
lemma radius_tendsto_mul {F : Filter A} {x : D} {z : ℝ≥0∞} {f : A → D} {g : A → ℝ≥0∞}
    (hf : Tendsto f F (𝓝 x)) (hg : Tendsto g F (𝓝 z)) :
    Tendsto (fun a => radius (f a) * g a) F (𝓝 (radius x * z)) :=
  ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (continuous_radial.continuousAt.tendsto.comp hf))
    (.inl (ENNReal.ofReal_pos.mpr (radial_pos x)).ne') hg (.inr ENNReal.ofReal_ne_top)

namespace RawTriangle

variable {I : Type} {m : I → I → Measure D} (h : RawTriangle m)
variable {i j : I} {x : D}

include h

lemma side {F : Filter A} [F.NeBot] {f g : A → D} {z w : ℝ≥0∞}
    (tf : Tendsto f F (𝓝[off] x)) (tg : Tendsto g F (𝓝[off] x))
    (tz : Tendsto (raw (m i j) ∘ f) F (𝓝 z)) (tw : Tendsto (raw (m i j) ∘ g) F (𝓝 w))
    (ne : ∀ᶠ a in F, time (f a) ≠ time (g a)) :
    w ≤ z := by
  obtain ⟨tf,hf⟩ := tendsto_nhdsWithin_iff.mp tf
  obtain ⟨tg,hg⟩ := tendsto_nhdsWithin_iff.mp tg
  have off' : ∀ᶠ a in F, (f a)⁻¹ * g a ∈ off := by
    simpa [off,time_mul,neg_add_eq_zero] using ne
  have t : Tendsto (fun a => (f a)⁻¹ * g a) F (𝓝[off] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tf.inv.mul tg,off'⟩
  have u := tz.add (radius_tendsto_mul tf ((h.near_one j).comp t))
  rw [mul_zero, add_zero] at u
  refine le_of_tendsto_of_tendsto tw u ?_
  filter_upwards [hf,hg,off'] with a af ag ao
  simpa using h.step i j j af ao (by simpa)

lemma limit (i j : I) (x : D) : ∃ z, Tendsto (raw (m i j)) (𝓝[off] x) (𝓝 z) := by
  let p t := shift D t * x
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  let z := (U.map (raw (m i j) ∘ p)).lim
  have tz : Tendsto (raw (m i j) ∘ p) U (𝓝 z) := (U.map _).le_nhds_lim
  refine ⟨z,(tendsto_iff_ultrafilter ..).mpr (fun G hG => ?_)⟩
  let w := (G.map (raw (m i j))).lim
  have tw : Tendsto (raw (m i j)) G (𝓝 w) := (G.map _).le_nhds_lim
  let F := (U : Filter ℝ).curry (G : Filter D)
  have t : Tendsto Prod.fst F U := tendsto_fst.mono_left curry_le_prod
  have s : Tendsto Prod.snd F G := tendsto_snd.mono_left curry_le_prod
  have tf : Tendsto (p ∘ Prod.fst) F (𝓝[off] x) :=
    (right_off x).comp (t.mono_right (Ultrafilter.of_le _))
  have tg := s.mono_right hG
  have ne : ∀ᶠ a in F, time (p a.1) ≠ time a.2 := by
    unfold F
    rw [eventually_curry_iff]
    apply (Ultrafilter.of_le _)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have e : time x < time (p t) := by simpa [p,time_mul] using ht
    filter_upwards [hG (mem_nhdsWithin_of_mem_nhds
      ((continuous_time.tendsto x) (gt_mem_nhds e)))] with y (hy : time y < _)
    exact hy.ne'
  have : F.NeBot := by
    constructor; intro e
    have h : ∀ᶠ _ in F, False := by simp [e]
    exact (eventually_curry_iff.mp h).exists.choose_spec.exists.choose_spec
  have e : z = w := le_antisymm
    (h.side tg tf (tw.comp s) (tz.comp t) (ne.mono (fun _ => Ne.symm)))
    (h.side tf tg (tz.comp t) (tw.comp s) ne)
  rw [e]
  exact tw

omit h [BallGeometry D] [AtInfinity D] in
lemma off_val (x : D) :
    Tendsto ((↑) : off → D) (comap Subtype.val (𝓝 x)) (𝓝[off] x) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall Subtype.property⟩

lemma continuity (i j : I) : Continuous (costE (m i j)) :=
  dense_off.continuous_extend (fun x => by
    obtain ⟨z,t⟩ := h.limit i j x
    exact ⟨z,t.comp (off_val x)⟩)

lemma ext_limit (i j : I) (x : D) :
    Tendsto (raw (m i j)) (𝓝[off] x) (𝓝 (costE (m i j) x)) := by
  obtain ⟨z,t⟩ := h.limit i j x
  have e : costE (m i j) x = z := dense_off.extend_eq_of_tendsto (t.comp (off_val x))
  rw [e]; exact t

lemma eq_raw (i j : I) (hx : x ∈ off) : costE (m i j) x = raw (m i j) x := by
  have t := h.ext_limit i j x
  rw [isOpen_off.nhdsWithin_eq hx] at t
  exact tendsto_nhds_unique (t.comp (tendsto_const_nhds (f := pure ()))) tendsto_const_nhds

lemma stepE (i j k : I) (x y : D) :
    costE (m i k) (x*y) ≤ costE (m i j) x + radius x * costE (m j k) y := by
  let p (x : D) t := shift D t * x
  have s (x) : Tendsto (p x) (𝓝[>] 0) (𝓝 x) :=
    (right_off x).mono_right nhdsWithin_le_nhds
  have u : Tendsto (fun t => p x t * p y t) (𝓝[>] 0) (𝓝[off] (x*y)) := by
    apply tendsto_off ((s x).mul (s y))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [p,time_mul,time_shift]; linarith
  refine le_of_tendsto_of_tendsto ((h.ext_limit i k _).comp u)
    (((h.ext_limit i j _).comp (right_off x)).add
      (radius_tendsto_mul (s x) ((h.ext_limit j k _).comp (right_off y)))) ?_
  filter_upwards [(right_off x) self_mem_nhdsWithin,(right_off y) self_mem_nhdsWithin,
    u self_mem_nhdsWithin] with _ hx hy hxy
  exact h.step i j k hx hy hxy

lemma same_zero (i : I) : costE (m i i) 1 = 0 := by
  have := (right_off (1:D)).neBot
  exact tendsto_nhds_unique (h.ext_limit i i 1) (h.near_one i)

lemma flipE (i j : I) (x : D) : costE (m i j) x = radius x * costE (m j i) x⁻¹ := by
  have := (right_off x).neBot
  have u : Tendsto id (𝓝[off] x) (𝓝 x) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have v : Tendsto Inv.inv (𝓝[off] x) (𝓝[off] x⁻¹) :=
    tendsto_nhdsWithin_iff.mpr ⟨u.inv,mem_of_superset self_mem_nhdsWithin (fun _ => inv_off)⟩
  refine tendsto_nhds_unique (h.ext_limit i j x)
    ((radius_tendsto_mul u ((h.ext_limit j i _).comp v)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx using (h.flip i j hx).symm

lemma boundE (ne : m i j ≠ 0) (x : D) : costE (m i j) x ≤ 1 + radius x := by
  obtain ⟨y,hy,fin⟩ := h.finite_point ne
  have := (right_off x).neBot
  refine le_of_tendsto_of_tendsto (h.ext_limit i j x)
    (((ENNReal.tendsto_ofReal (continuous_radial.tendsto x)).mono_left nhdsWithin_le_nhds).const_add 1) ?_
  filter_upwards [self_mem_nhdsWithin] with _ hz using h.upper hy fin hz

lemma error (i j : I) (x y : D) :
    costE (m i j) y ≤ costE (m i j) x + radius x * costE (diagonal D) (x⁻¹*y) := by
  have t := h.stepE i j j x (x⁻¹*y)
  rwa [mul_inv_cancel_left,h.diag] at t

end RawTriangle

variable (D) in
def weightE (a : ℝ≥0∞) := (a ^ ballDim D)⁻¹

omit [AtInfinity D] in
lemma weightE_strictAnti : StrictAnti (weightE D) :=
  fun _ _ e => ENNReal.inv_lt_inv.mpr ((ENNReal.pow_lt_pow_left_iff (ballDim_ne D)).mpr e)

omit [AtInfinity D] in
lemma continuous_weightE : Continuous (weightE D) :=
  continuous_inv.comp (ENNReal.continuous_pow _)

omit [BallGeometry D] [AtInfinity D] in
lemma exists_bump {U : Set D} (u : IsOpen U) (n : U.Nonempty) :
    ∃ f, NTest U f ∧ ∫ x, f x ∂vol = (1:ℝ) := by
  obtain ⟨x,hx⟩ := n
  obtain ⟨f,hf,-,p⟩ := NTest.cutoff u isCompact_singleton (singleton_subset_iff.mpr hx)
  have h : 0 < ∫ y, f y ∂vol :=
    integral_pos_of_integrable_nonneg_nonzero hf.continuous
      (hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport)
      hf.nonneg (show f x ≠ 0 by rw [p x rfl]; exact one_ne_zero)
  exact ⟨_,hf.mul_left continuous_const (fun _ => inv_nonneg.mpr h.le),
    by rw [integral_const_mul,inv_mul_cancel₀ h.ne']⟩

namespace RawTriangle

variable {I : Type} {m : I → I → Measure D} (h : RawTriangle m)

include h

local notation "ofR" => ENNReal.ofReal

lemma densityE (i j : I) :
    m i j = (vol.restrict off).withDensity (fun x => weightE D (costE (m i j) x)) := by
  refine (h.density i j).trans (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem isOpen_off.measurableSet] with x hx
  rw [h.eq_raw _ _ hx,low_raw]; rfl

variable {f : D → ℝ}

lemma density_int (i j : I) (hf : NTest off f) :
    ofR (∫ x, f x ∂(m i j)) = ∫⁻ x, weightE D (costE (m i j) x) * ofR (f x) ∂vol := by
  rw [ofReal_integral_eq_lintegral_ofReal ((h.loc i j).loc.integrable hf.toTestOn)
    (.of_forall hf.nonneg)]
  conv => lhs; rw [h.densityE,
    lintegral_withDensity_eq_lintegral_mul _ (f := fun x => weightE D (costE (m i j) x))
      (continuous_weightE.comp (h.continuity i j)).measurable
      hf.continuous.measurable.ennreal_ofReal]
  apply setLIntegral_eq_of_support_subset
  intro x hx
  apply hf.mem
  intro e
  exact hx (by simp [e])

omit h [BallGeometry D] [AtInfinity D] in
lemma constant_int (hf : NTest off f) (ef : ∫ x, f x ∂vol = (1:ℝ)) (a : ℝ≥0∞) :
    (∫⁻ x, a * ofR (f x) ∂vol) = a := by
  rw [lintegral_const_mul _ hf.continuous.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal
      (hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport)
      (.of_forall hf.nonneg),ef,ENNReal.ofReal_one,mul_one]

variable {i j : I}

lemma score_le (hf : NTest off f) (ef : ∫ x, f x ∂vol = (1:ℝ)) {a : ℝ≥0∞}
    (lo : ∀ x, f x ≠ 0 → a ≤ costE (m i j) x) :
    ofR (∫ x, f x ∂(m i j)) ≤ weightE D a := by
  rw [h.density_int _ _ hf, ← constant_int hf ef (weightE D a)]
  apply lintegral_mono
  intro x
  by_cases ne : f x = 0
  · simp [ne]
  exact mul_le_mul_left (weightE_strictAnti.antitone (lo x ne)) _

lemma le_score (hf : NTest off f) (ef : ∫ x, f x ∂vol = (1:ℝ)) {a : ℝ≥0∞}
    (hi : ∀ x, f x ≠ 0 → costE (m i j) x ≤ a) :
    weightE D a ≤ ofR (∫ x, f x ∂(m i j)) := by
  rw [h.density_int _ _ hf, ← constant_int hf ef (weightE D a)]
  apply lintegral_mono
  intro x
  by_cases ne : f x = 0
  · simp [ne]
  exact mul_le_mul_left (weightE_strictAnti.antitone (hi x ne)) _

end RawTriangle

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
