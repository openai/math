module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatSmoothedSolutions

/-!
# Supercaloric barrier
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind} {m : Face k}

structure Grade (m : Face k) (F : ℝ → k.Plane → ℝ) (t : ℝ) (x : k.Plane) (r : ℝ) : Prop where
  cont : ContinuousAt (Function.uncurry F) (t,x)
  nice : m.Nice (F t) x
  slope : ∃ n, HasDerivAt (fun s => F s x) n t ∧ m.lap (F t) x + r ≤ n

namespace Grade
variable {F G : ℝ → k.Plane → ℝ} {t : ℝ} {x : k.Plane} {r c : ℝ}

lemma mono (h : Grade m F t x r) (l : c ≤ r) : Grade m F t x c :=
  ⟨h.cont,h.nice,let ⟨n,w,e⟩ := h.slope; ⟨n,w,(add_le_add le_rfl l).trans e⟩⟩

lemma add (h : Grade m F t x r) (g : Grade m G t x c) :
    Grade m (fun s y => F s y + G s y) t x (r+c) := by
  obtain ⟨n,w,e⟩ := h.slope
  obtain ⟨l,u,d⟩ := g.slope
  refine ⟨h.cont.add g.cont,h.nice.add g.nice,n+l,w.add u,?_⟩
  change m.lap (F t + G t) x + _ ≤ _
  rw [Face.lap_add h.nice g.nice]
  linarith

lemma mul (h : Grade m F t x r) (hc : 0 ≤ c) :
    Grade m (fun s y => c * F s y) t x (c * r) := by
  obtain ⟨n,w,e⟩ := h.slope
  refine ⟨continuousAt_const.mul h.cont,h.nice.smul c,c*n,w.const_mul c,?_⟩
  change m.lap (c • F t) x + _ ≤ _
  rw [Face.lap_smul h.nice,←mul_add]
  exact mul_le_mul_of_nonneg_left e hc

lemma time {f : ℝ → ℝ} (h : HasDerivAt f r t) :
    Grade m (fun s _ => f s) t x r :=
  ⟨h.continuousAt.comp continuousAt_fst,m.nice_const _ _,r,h,by rw [m.lap_const,zero_add]⟩

lemma const (a : ℝ) : Grade m (fun _ _ => a) t x 0 := time (hasDerivAt_const _ a)

lemma steady {f : k.Plane → ℝ} (h : m.Nice f x) :
    Grade m (fun _ => f) t x (-m.lap f x) :=
  ⟨h.cont.comp continuousAt_snd,h,0,hasDerivAt_const ..,by simp⟩

end Grade

variable {D H : ℝ → k.Plane → ℝ} {a t : ℝ} {x : k.Plane}

lemma SmoothSubsolution.no_peak (hd : SmoothSubsolution m D x) {r} (h : Grade m H t x r) (hr : 0 < r)
    (ha : 0 ≤ a) (ht : a < t) (space : IsLocalMax (D t - H t) x)
    (time : ∀ s ∈ Icc a t, D s x - H s x ≤ D t x - H t x) : False := by
  have tt := ha.trans_lt ht
  have l := Face.lap_nonpos ((hd.nice tt.le).sub h.nice) space
  rw [Face.lap_sub (hd.nice tt.le) h.nice] at l
  obtain ⟨n,der,e⟩ := h.slope
  have pos : 0 < n - m.lap (D t) x := by linarith
  let f s := H s x - ∫ u in t..s, m.lap (D u) x
  have d : HasDerivAt f (n - m.lap (D t) x) t :=
    der.sub (intervalIntegral.integral_hasDerivAt_right .refl
      ⟨Ici 0,Ici_mem_nhds tt,hd.continuous.aestronglyMeasurable measurableSet_Ici⟩
      (hd.continuous.continuousAt (Ici_mem_nhds tt)))
  obtain ⟨s,⟨l₁,l₂⟩,p⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht)).and
    ((d.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).eventually (eventually_gt_nhds pos))).exists
  rw [slope_def_field,lt_div_iff_of_neg (by linarith)] at p
  rw [show f t = H t x by simp [f]] at p
  dsimp [f] at p
  rw [intervalIntegral.integral_symm] at p
  linarith [hd.melt (ha.trans l₁.le) l₂.le,time s ⟨l₁.le,l₂.le⟩]

lemma SmoothSubsolution.compare {b : ℝ} {K : Set k.Plane} (ha : 0 ≤ a) (hk : IsCompact K)
    (hd : ∀ x ∈ interior K, SmoothSubsolution m D x)
    (hc : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ K))
    (hg : ∀ t ∈ Icc a b, ∀ x ∈ K, Grade m H t x 0)
    (hs : ∀ t ∈ Icc a b, ∀ x ∈ K, t = a ∨ x ∉ interior K → D t x ≤ H t x)
    (ht : t ∈ Icc a b) (hx : x ∈ K) : D t x ≤ H t x := by
  by_contra! w
  obtain ⟨ε, hε, e⟩ : ∃ ε : ℝ, 0 < ε ∧ H t x + ε * t < D t x := by
    have c : Tendsto (fun ε : ℝ => H t x + ε * t) (𝓝[>] 0) (𝓝 (H t x)) := by
      have id : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (id.mul_const t).const_add (H t x)
    exact (eventually_mem_nhdsWithin.and (c.eventually (eventually_lt_nhds w))).exists
  let f s y := H s y + ε * s
  have hf s (hs : s ∈ Icc a b) y (hy : y ∈ K) : Grade m f s y ε :=
    ((hg s hs y hy).add (Grade.time ((hasDerivAt_id' s).const_mul ε))).mono (by simp)
  obtain ⟨⟨u,y⟩,⟨hu,hy⟩,max⟩ := (isCompact_Icc.prod hk).exists_isMaxOn
    ⟨(t,x), ht,hx⟩ (hc.sub (show ContinuousOn (Function.uncurry f) _ from
      fun _ hp => (hf _ hp.1 _ hp.2).cont.continuousWithinAt))
  change u ∈ _ at hu
  change y ∈ _ at hy
  have top {s z} (hs : s ∈ Icc a b) (hz : z ∈ K) :
      D s z - f s z ≤ D u y - f u y := max (show (s,z) ∈ _ from ⟨hs,hz⟩)
  have v : ¬ (u = a ∨ y ∉ interior K) := by
    intro h
    have := top ht hx
    unfold f at this
    linarith [hs u hu y hy h,mul_nonneg hε.le (ha.trans hu.1)]
  push Not at v
  exact (hd y v.2).no_peak (hf u hu y hy) hε ha (hu.1.lt_of_ne (Ne.symm v.1))
    (mem_of_superset (mem_interior_iff_mem_nhds.mp v.2) (fun _ hz => top hu hz))
    (fun s hs => top ⟨hs.1,hs.2.trans hu.2⟩ hy)

variable [Keel] [QuotientMetricLaws]

lemma Sketch.compare {W s : Set k.Plane} (hw : IsCompact W) (hs : IsOpen s)
    (sub : s ⊆ W) (hd : Sketch m s D) {b : ℝ}
    (hc : ContinuousOn (Function.uncurry D) (Icc 0 b ×ˢ W))
    (hg : ∀ t ∈ Icc 0 b, ∀ x ∈ W, Grade m H t x 0)
    (hsides : ∀ t ∈ Icc 0 b, ∀ x ∈ W, t = 0 ∨ x ∉ s → D t x ≤ H t x)
    (ht : t ∈ Icc 0 b) (hx : x ∈ W) : D t x ≤ H t x := by
  have := Keel.proper k
  by_contra! d
  let ε := (D t x - H t x) / 4
  have e : 0 < ε := by unfold ε; linarith
  let f := Function.uncurry D - Function.uncurry H
  have c : ContinuousOn f (Icc 0 b ×ˢ W) :=
    hc.sub fun _ hp => (hg _ hp.1 _ hp.2).cont.continuousWithinAt
  let K := Prod.snd '' ((Icc 0 b ×ˢ W) ∩ f ⁻¹' Ici ε)
  have hk : IsCompact K := by
    exact ((isCompact_Icc.prod hw).of_isClosed_subset
      (c.preimage_isClosed_of_isClosed (isCompact_Icc.prod hw).isClosed isClosed_Ici)
      inter_subset_left).image continuous_snd
  have ks : K ⊆ s := by
    rintro _ ⟨⟨u,y⟩,⟨⟨hu,hy⟩,d'⟩,rfl⟩
    by_contra h
    change ε ≤ D u y - H u y at d'
    linarith [hsides u hu y hy (.inr h)]
  obtain ⟨P,hp,kp,ps⟩ := exists_compact_between hk hs ks
  obtain ⟨r,rp,rs⟩ := hp.exists_cthickening_subset_open hs ps
  obtain ⟨δ,δp,j⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hw).uniformContinuousOn_of_continuous hc) ε e
  obtain ⟨p,rad⟩ := puff m (lt_min rp (half_pos δp))
  have reach y (hy : y ∈ P) : closedBall y p.radius ⊆ cthickening r P :=
    subset_trans (closedBall_subset_closedBall (rad.le.trans (min_le_left ..)))
      (closedBall_subset_cthickening hy r)
  have near (u) (hu : u ∈ Icc 0 b) (y) (hy : y ∈ P) :
      D u y - ε ≤ p.avg (D u) y ∧ p.avg (D u) y ≤ D u y + ε := by
    have hf := hd.int ((reach y hy).trans rs) (isCompact_closedBall ..) u hu.1
    have clos (z) (hz : z ∈ closedBall y p.radius) : |D u z - D u y| < ε := by
      rw [←Real.dist_eq]
      refine j (u,z) ⟨hu,sub (rs (reach y hy hz))⟩ (u,y) ⟨hu,sub (ps hy)⟩ ?_
      simpa [Prod.dist_eq] using
        ((mem_closedBall.mp hz).trans_lt (rad.trans_lt
          ((min_le_right ..).trans_lt (half_lt_self δp))))
    exact ⟨p.avg_lower hf (Eventually.of_forall fun z hz => by linarith [(abs_lt.mp (clos z hz)).1]),
      p.avg_bound hf (Eventually.of_forall fun z hz => by linarith [(abs_lt.mp (clos z hz)).2])⟩
  have px : x ∈ P := interior_subset (kp ⟨(t,x),⟨⟨ht,hx⟩,
    show ε ≤ D t x - H t x by unfold ε; linarith⟩,rfl⟩)
  have cmp : p.avg (D t) x ≤ H t x + 2*ε := by
    refine SmoothSubsolution.compare (D := fun t => p.avg (D t)) (H := fun t y => H t y + 2*ε)
      le_rfl hp (fun y hy => hd.smoothSubsolution rs (hp.cthickening) p
        ((eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hy)).mono reach))
      ((hd.avg_cont rs hp.cthickening p hp reach).mono
        (prod_mono Icc_subset_Ici_self .rfl))
      (fun t ht y hy => ((hg t ht y (sub (ps hy))).add (.const _)).mono (by simp))
      ?_ ht px
    intro u hu y hy h
    refine (near u hu y hy).2.trans ?_
    rcases h with h|h
    · linarith [hsides u hu y (sub (ps hy)) (.inl h)]
    · by_contra! g
      exact h (kp ⟨(u,y),⟨⟨hu,sub (ps hy)⟩,show ε ≤ D u y - H u y by linarith⟩,rfl⟩)
  have := (near t ht x px).1.trans cmp
  unfold ε at this
  linarith

omit [Keel] [QuotientMetricLaws] in
lemma curv_nn (k) : 0 ≤ curv k := by cases k <;> simp [curv]

omit [QuotientMetricLaws] in
lemma Grade.crater (q : k.Plane) (M : ℝ) :
    Grade m (fun _ y => M - gauge q y) t x 1 := by
  apply (Grade.steady ((m.nice_const M x).sub (m.nice_gauge q x))).mono
  rw [Face.lap_sub (m.nice_const M x) (m.nice_gauge q x),
    m.lap_const,(m.jets q x).1]
  linarith [mul_nonneg (curv_nn k) (gauge_nonneg q x)]
lemma Sketch.steady {W s : Set k.Plane} (hw : IsCompact W) (hs : IsOpen s)
    (sub : s ⊆ W) {F B} (hd : Sketch m s (fun _ => F)) (hc : ContinuousOn F W)
    (hg : ∀ t, ∀ x ∈ W, Grade m (fun _ => B) t x 0)
    (hsides : ∀ x ∈ W, x ∉ s → F x ≤ B x)
    (hx : x ∈ W) : F x ≤ B x := by
  obtain ⟨C,c⟩ := hw.bddAbove_image ((hc.sub (show ContinuousOn B W from
    fun y hy => (hg 0 y hy).nice.cont.continuousWithinAt)))
  obtain ⟨M,e⟩ := hw.bddAbove_image (show ContinuousOn (gauge x) W from
    fun y _ => (m.nice_gauge x y).cont.continuousWithinAt)
  have tend : Tendsto (fun r => B x + r * M) (𝓝[>] 0) (𝓝 (B x)) := by
    have id : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (id.mul_const M).const_add (B x)
  apply ge_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  let T := |C| / r
  let barrier t y := B y + r * ((M - gauge x y) + (T - t))
  suffices F x ≤ barrier T x by simpa [barrier] using this
  refine hd.compare hw hs sub (hc.comp continuousOn_snd (fun _ h => h.2)) ?_ ?_
    (right_mem_Icc.mpr (show 0 ≤ T by unfold T; positivity)) hx
  · intro t _ y hy
    exact ((hg t y hy).add (((Grade.crater x M).add
      (.time ((hasDerivAt_id' t).const_sub T))).mul hr.le)).mono (by simp)
  · intro t ht y hy h
    have z := mul_nonneg hr.le (sub_nonneg.mpr (e (mem_image_of_mem _ hy)))
    unfold barrier
    rcases h with h|h
    · have lb : F y - B y ≤ C := c (mem_image_of_mem _ hy)
      have rt : r * T = |C| := mul_div_cancel₀ _ hr.ne'
      rw [h]
      linarith [le_abs_self C]
    · linarith [hsides y hy h,mul_nonneg hr.le (sub_nonneg.mpr ht.2)]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
