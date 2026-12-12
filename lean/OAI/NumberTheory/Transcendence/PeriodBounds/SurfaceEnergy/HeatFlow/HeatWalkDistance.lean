module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDiskStep
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers

/-!
# Travel along walks

Compare also IteratedPeriods Tall.Cube.Heating (analogous functoriality of a different heat).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u v

lemma pace_pos {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 < pace t n := by
  unfold pace; positivity

lemma schedule {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (pace t) atTop (𝓝[>] 0) ∧
    Tendsto (fun n : ℕ => n * pace t n ^ 2 / 4) atTop (𝓝 t) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h' := h.const_add t
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (pace_pos ht)⟩
    unfold pace
    simpa [← div_eq_mul_inv] using (h'.mul h).sqrt.const_mul 2
  · have v := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul h'
    simp only [sub_zero, add_zero, one_mul] at v
    refine v.congr fun n => ?_
    rw [pace, mul_pow (2 : ℝ), Real.sq_sqrt (by positivity)]
    field_simp
    ring

lemma walk_limit_aux {ι : Type*} {l : Filter ι}
    {t : ℝ} {r : ι → ℝ} {n : ι → ℕ}
    (hr : Tendsto r l (𝓝[>] (0 : ℝ)))
    (hn : Tendsto (fun i => n i * r i^2 / 4) l (𝓝 t)) :
    (∀ᶠ i in l, r i ∈ Ioc 0 1 ∧ n i * r i^2 ≤ 4*(t+1)) ∧
    Tendsto (fun i => r i + |t - n i * r i^2 / 4|) l (𝓝 0) := by
  constructor
  · filter_upwards [hr.eventually_mem (Ioc_mem_nhdsGT zero_lt_one),
      hn.eventually_le_const (lt_add_one t)] with i hi hi'
    exact ⟨hi, by linarith⟩
  · simpa using (tendsto_nhds_of_tendsto_nhdsWithin hr).add
      ((tendsto_const_nhds (x := t)).sub hn).abs

variable {k : Kind} {X : Type*} [MetricSpace X] [WSpace X] {f : k.Plane → X}

lemma lit_of_tendsto (hf : Continuous f) (F : ℝ → k.Plane → X) (h0 : F 0 = f)
    (h : ∀ t, 0 ≤ t → ∀ x, Tendsto (fun n => walk (pace t n) n f x) atTop (𝓝 (F t x))) :
    Lit f ∧ ∀ t, 0 ≤ t → flow f t = F t := by
  have e : ∀ t, 0 ≤ t → flow f t = F t := fun t ht =>
    funext fun x => (h t ht x).limUnder_eq
  exact ⟨⟨hf, (e 0 le_rfl).trans h0, fun _ ht => e _ ht ▸ h _ ht⟩, e⟩

lemma walk_limit {ι : Type*} {l : Filter ι}
    {t : ℝ} {r : ι → ℝ} {n : ι → ℕ}
    (hr : Tendsto r l (𝓝[>] (0 : ℝ)))
    (hn : Tendsto (fun i => n i * r i^2 / 4) l (𝓝 t))
    (x) {y : X} {A : ℝ}
    (e : ∀ r ∈ Ioc 0 1, ∀ n : ℕ, n * r^2 ≤ 4*(t+1) →
      dist (walk r n f x) y ^ 2 ≤ A * (r + |t - n * r^2 / 4|)) :
    Tendsto (fun i => walk (r i) (n i) f x) l (𝓝 y) := by
  obtain ⟨ev,tl⟩ := walk_limit_aux hr hn
  have b := (tl.const_mul A).sqrt
  rw [mul_zero, Real.sqrt_zero] at b
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (ev.mono fun _ h => Real.le_sqrt_of_sq_le (e _ h.1 _ h.2)) b

variable [Keel] [QuotientMetricLaws] [DiskSpace X]
variable {r t : ℝ}

lemma walk_pre (hf : Continuous f) (a : k.Plane → k.Plane) (ha : Hol a) (hi : Isometry a)
    (hr : 0 < r) (n) : walk r n (f ∘ a) = walk r n f ∘ a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk_succ, ih, walk_succ]
    exact funext (hop_pre (walk_cont hf hr n) a ha hi hr)

lemma Lit.pre (hf : Lit f) (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) :
    Lit (f ∘ a) ∧ ∀ t, 0 ≤ t → flow (f ∘ a) t = flow f t ∘ a := by
  apply lit_of_tendsto (hf.continuous.comp a.continuous) _ (by rw [hf.zero])
  exact fun t ht x => (hf.tendsto ht (a x)).congr fun n =>
    congrFun (walk_pre hf.continuous a ha a.isometry (pace_pos ht n) n).symm _

lemma walk_pair {Y : Type*} [MetricSpace Y] [WSpace Y] [DiskSpace Y]
    {g : k.Plane → Y} (P : X → Y → Prop) (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ (u : C(Circle, X)) (v : C(Circle, Y)), (∀ z, P (u z) (v z)) →
      P (wCenter u) (wCenter v))
    (h : ∀ x, P (f x) (g x)) (hr : 0 < r) (n) :
    ∀ x, P (walk r n f x) (walk r n g x) :=
  walk_rule (fun s => P (s ())) (fun _ => hf) hg (fun u => hp (u ())) h hr n

lemma walk_mem (hf : Continuous f) {s : Set X} (hw : WClosed s) (h : ∀ x, f x ∈ s)
    (hr : 0 < r) (n) : ∀ x, walk r n f x ∈ s := by
  exact walk_pair (fun x _ => x ∈ s) hf hf (fun u _ => hw u) h hr n

lemma Lit.flow_mem (hf : Lit f) {s : Set X} (hs : IsClosed s)
    (hw : WClosed s) (h : ∀ x, f x ∈ s) (ht : 0 ≤ t) (x) : flow f t x ∈ s :=
  hs.mem_of_tendsto (hf.tendsto ht x) <| Eventually.of_forall fun _ =>
    walk_mem hf.continuous hw h (pace_pos ht _) _ _

variable {Y : Type*} [MetricSpace Y] [WSpace Y] [DiskSpace Y] {s : Set X} {b : X → Y}

lemma WOn.walk_map (hb : WOn s b) (hf : Continuous f) (h : ∀ x, f x ∈ s)
    (hr : 0 < r) (n) :
    walk r n (b ∘ f) = b ∘ walk r n f := by
  refine funext fun x => (walk_pair (fun x y => x ∈ s ∧ b x = y)
    hf (hb.continuousOn.comp_continuous hf h) ?_ (fun x => ⟨h x,rfl⟩) hr n x).2.symm
  intro u v p
  have s z := (p z).1
  exact ⟨hb.stable u s, hb.map u v s fun z => (p z).2⟩

lemma WOn.post (hb : WOn s b) (hf : Lit f) (h : ∀ x, f x ∈ s) :
    Lit (b ∘ f) ∧ ∀ t, 0 ≤ t → flow (b ∘ f) t = b ∘ flow f t := by
  refine lit_of_tendsto (hb.continuousOn.comp_continuous hf.continuous h) _
    (by rw [hf.zero]) (fun t ht x => ?_)
  have w := tendsto_nhdsWithin_iff.mpr
    ⟨hf.tendsto ht x, Eventually.of_forall fun _ =>
      walk_mem hf.continuous hb.stable h (pace_pos ht _) _ _⟩
  have c := hb.continuousOn _ (hf.flow_mem hb.closed hb.stable h ht x)
  exact (c.tendsto.comp w).congr fun n => by
    rw [hb.walk_map hf.continuous h (pace_pos ht n)]
    rfl

lemma Bus.of_prerequisites : Bus.{u,v} where
  map hf _ _ hb h := by
    obtain ⟨lit,e⟩ := hb.post hf h
    have m := fun t ht => hf.flow_mem hb.closed hb.stable h (t := t) ht
    refine ⟨lit, e, fun d P T A g => ⟨?_,?_,?_⟩⟩
    · intro t ht x y hxy
      rw [e _ ht.1]
      exact (d _ (m _ ht.1 _) _ (m _ ht.1 _)).trans (g.space ht hxy)
    · intro t u ht hu x
      rw [e _ ht.1, e _ hu.1]
      exact (d _ (m _ ht.1 _) _ (m _ hu.1 _)).trans (g.time ht hu x)
    · intro t r ht hr n hn x
      rw [e _ ht.1,hb.walk_map hf.continuous h hr.1]
      exact (pow_le_pow_left₀ dist_nonneg (d _ (walk_mem hf.continuous hb.stable h hr.1 n _) _
        (m _ ht.1 _)) 2).trans (g.error ht hr n hn x)

omit [Keel] [QuotientMetricLaws] [DiskSpace X] [DiskSpace Y] in
lemma wOn_univ (hb : WMap b) : WOn univ b :=
  ⟨isClosed_univ, fun _ _ => trivial, hb.continuous.continuousOn, fun _ _ _ => hb.map _ _⟩

lemma Lit.post (hf : Lit f) (hb : WMap b) :
    Lit (b ∘ f) ∧ ∀ t, 0 ≤ t → flow (b ∘ f) t = b ∘ flow f t :=
  (wOn_univ hb).post hf fun _ => trivial

lemma Lit.eqv (hf : Lit f)
    (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) {b : X → X} (hb : WMap b)
    (he : ∀ x, f (a x) = b (f x)) (ht : 0 ≤ t) (x) :
    flow f t (a x) = b (flow f t x) := by
  have e := (hf.pre a ha).2 _ ht
  rw [show f ∘ a = b ∘ f from funext he, (hf.post hb).2 _ ht] at e
  exact congrFun e.symm x

lemma walk_eqv (hf : Continuous f)
    (a : k.Plane → k.Plane) (ha : Hol a) (hi : Isometry a)
    {b : X → X} (hb : WMap b)
    (he : ∀ x, f (a x) = b (f x)) (hr : 0 < r) (n : ℕ) (x) :
    walk r n f (a x) = b (walk r n f x) := by
  have e := walk_pre hf a ha hi hr n
  rw [show f ∘ a = b ∘ f from funext he,
    (wOn_univ hb).walk_map hf (fun _ => trivial) hr] at e
  exact congrFun e.symm x

lemma hop_eqv (hf : Continuous f)
    (a : k.Plane → k.Plane) (ha : Hol a) (hi : Isometry a)
    {b : X → X} (hb : WMap b)
    (he : ∀ x, f (a x) = b (f x)) (hr : 0 < r) (x) :
    hop r f (a x) = b (hop r f x) := by
  exact walk_eqv hf a ha hi hb he hr 1 x

lemma tensor_lit {ι : Type} [Finite ι]
    {X : ι → Type u} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, DiskSpace (X i)]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [DiskSpace Y]
    {f : ∀ i, k.Plane → X i} (hf : ∀ i, Lit (f i))
    (b : (∀ i, X i) → Y) (hb : Continuous b)
    (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, Y)),
      (∀ z, b (fun i => u i z) = v z) → b (fun i => wCenter (u i)) = wCenter v) :
    let h := fun x => b (fun i => f i x)
    Lit h ∧ ∀ t, 0 ≤ t → ∀ x, flow h t x = b (fun i => flow (f i) t x) := by
  intro g
  have cg : Continuous g := hb.comp (continuous_pi fun i => (hf i).continuous)
  obtain ⟨lg,eq⟩ := lit_of_tendsto cg (fun t x => b (fun i => flow (f i) t x))
    (by simp only [fun i => (hf i).zero]; rfl)
    (fun _ ht x =>
      (hb.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i => (hf i).tendsto ht x)).congr
        fun n => walk_rule (fun s y => b s = y) (fun i => (hf i).continuous) cg hw
          (fun _ => rfl) (pace_pos ht n) _ x)
  exact ⟨lg,fun _ ht => congrFun (eq _ ht)⟩

-- Separate head for typeclass inference.
private def pairFamily (X Y : Type u) (i : Bool) : Type u := Bool.rec X Y i

lemma Functorial.of_prerequisites : Functorial.{u,v} where
  pre hf := hf.pre
  post hf := hf.post
  tensor hf := tensor_lit hf
  tensor₂ := by
    intro k X xm xw xd Y ym yw yd Z _ _ _ f g hf hg b hb h
    let T := pairFamily X Y
    let m : ∀ i, MetricSpace (T i) := Bool.rec xm ym
    let w : ∀ i, @WSpace (T i) (m i) := Bool.rec xw yw
    let d : ∀ i, @DiskSpace (T i) (m i) (w i) := Bool.rec xd yd
    let F : ∀ i, k.Plane → T i := Bool.rec f g
    have c (i : Bool) : Continuous (fun s : ∀ j, T j => s i) := continuous_apply i
    exact tensor_lit (f := F) (Bool.rec hf hg) (fun s => b (s false) (s true))
      (hb.continuous.comp ((c false).prodMk (c true)))
      (fun u => hb.map (u false) (u true))

lemma WalkReading.of_prerequisites [Hull] : WalkReading.{u} where
  descent ready _ hf he _ hr n := by
    refine ⟨walk_cont hf hr n, ?_, fun h => walk_lip h hr n⟩
    exact fun γ => walk_eqv hf γ.val (Hull.deck_hol ready.fleet.hol ready.fleet.cover γ)
      (Keel.deck_iso ready.fleet.toModel γ) (ready.maps γ) (he γ) hr n
  schedule _ ht := Heat.schedule ht
  rim_maps hc := hc.rim_map
  hop_interpolation hf _ hr x _ hc := by
    obtain ⟨u,hu⟩ := hc.trace hf
    refine ⟨⟨_,wholo_fill u, fun z => (fill_circle _ z).trans (hu z)⟩, fun w hw e => ?_⟩
    rw [hop_center hf hr hc u hu, hw.eq_fill u
        (fun z => (e z).trans (hu z).symm) (by simp), fill_zero]
  walk_limit := by
    intro k X _ _ f h t ht r n hr hn x
    obtain ⟨P,A,g⟩ := h (4*(t+1))
    exact Heat.walk_limit hr hn x fun _ hr n hn => g.error ⟨ht, by linarith⟩ hr n hn x

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
