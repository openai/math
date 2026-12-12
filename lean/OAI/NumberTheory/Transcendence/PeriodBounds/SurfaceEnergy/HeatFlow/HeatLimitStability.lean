module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatStability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.EquicontinuousLimits

/-!
# Stability under limits
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

namespace Stability

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {k : Kind}

section
variable {E : Type*} [MetricSpace E]

namespace CalmFamily

variable {f : ∀ i, E → X i} (hf : CalmFamily f)
include hf

lemma quiet (l : Filter ι) : Quiet l f :=
  fun x ε he => ⟨_, hf x ε he, Eventually.of_forall fun i _ hy => hy i⟩

lemma uc [CompactSpace E] (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ x y, dist x y < δ → ∀ i, dist (f i x) (f i y) < ε := by
  simpa using hf.ucNear isCompact_univ he

lemma steady {l : Filter ι} [l.NeBot]
    {Z : Type*} [MetricSpace Z] {b : ∀ i, X i → Z} (hb : ∀ i, Isometry (b i))
    {h : E → Z} (hl : ∀ x, Tendsto (fun i => b i (f i x)) l (𝓝 (h x))) :
    TendstoLocallyUniformly (fun i => b i ∘ f i) h l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε he x
  have he' : 0 < ε/3 := by positivity
  refine ⟨_, hf x _ he', ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hl x) _ he'] with i hi
  intro y hy
  have hy' (j) : dist (b j (f j y)) (b j (f j x)) < ε/3 :=
    (hb j).dist_eq _ _ |>.trans_lt (hy j)
  have hxy := le_of_tendsto ((hl y).dist (hl x)) (Eventually.of_forall fun j => (hy' j).le)
  dsimp
  grw [dist_triangle4 _ (h x) (b i (f i x)) _, hxy, dist_comm (h x), hi,
    dist_comm (b i (f i x)), hy' i]
  linarith

lemma ultra {U : Ultrafilter ι} {o : ∀ i, X i} {h : E → UL U o}
    (hl : ∀ x, UL.Lim (fun i => f i x) (h x)) : UL.LimC f h := by
  obtain ⟨g,-,hg⟩ := (hf.quiet U).exists_limC fun x => (hl x).bounded
  have : h = g := funext fun x => (hl x).unique (hg.point x)
  rwa [this]

end CalmFamily
end

variable [∀ i, WSpace (X i)] {f : ∀ i, k.Plane → X i}

abbrev cyl (k : Kind) : Set (ℝ × k.Plane) := Ici 0 ×ˢ univ

lemma cyl_calm (ht : ∀ T, ∃ P A, ∀ i, Track (f i) P T A) :
    CalmFamily (fun i => (cyl k).domRestrict (Function.uncurry (flow (f i)))) := by
  intro z ε he
  obtain ⟨P,A,b⟩ := ht (z.val.1+1)
  let s (y : cyl k) := y.val.1
  let p (y : cyl k) := y.val.2
  have hs : Tendsto s (𝓝 z) (𝓝 (s z)) := continuous_subtype_val.fst.tendsto z
  have hp : Tendsto p (𝓝 z) (𝓝 (p z)) := continuous_subtype_val.snd.tendsto z
  have hd := tendsto_const_nhds (x := p z) |>.dist hp
  have e := (hd.const_mul (A * P (p z))).add
    ((hs.sub (tendsto_const_nhds (x := s z))).abs.sqrt.const_mul (A * P (p z)))
  simp only [dist_self, sub_self, abs_zero, Real.sqrt_zero, mul_zero, add_zero] at e hd
  filter_upwards [e.eventually_lt_const he, hs.eventually_le_const (lt_add_one _),
    hd.eventually_le_const zero_lt_one] with y hy hys d
  intro i
  exact (dist_triangle_left _ _ (flow (f i) (s y) (p z))).trans_lt <|
    (add_le_add ((b i).space ⟨y.prop.1,hys⟩ d) ((b i).time ⟨y.prop.1,hys⟩
      ⟨z.prop.1,(lt_add_one _).le⟩ _)).trans_lt hy

lemma initial_calm (hf : ∀ i, Lit (f i)) (ht : ∀ T, ∃ P A, ∀ i, Track (f i) P T A) :
    CalmFamily f := by
  have hz : Continuous (fun x : k.Plane => (⟨(0,x),self_mem_Ici,trivial⟩ : cyl k)) := by fun_prop
  simpa only [Function.comp_def, domRestrict_apply, Function.uncurry_apply_pair,
    fun i => (hf i).zero] using (cyl_calm ht).comp hz

variable {Y : Type*} [MetricSpace Y] [WSpace Y] {l : Filter ι}
  {r : (∀ i, X i) → Y → Prop}

structure Pattern (l : Filter ι) (r : (∀ i, X i) → Y → Prop) : Prop where
  eye ⦃a b x y⦄ : r a x → r b y → Tendsto (fun i => dist (a i) (b i)) l (𝓝 (dist x y))
  sew ⦃a x⦄ : (∀ ε : ℝ, 0 < ε →
    ∃ b y, r b y ∧ (∀ i, dist (a i) (b i) < ε) ∧ dist x y < ε) → r a x
  middle (u : ∀ i, C(Circle, X i)) (v : C(Circle, Y)) :
    CalmFamily (fun i => u i) → (∀ z, r (fun i => u i z) (v z)) →
    r (fun i => wCenter (u i)) (wCenter v)

namespace Pattern
variable [l.NeBot] (p : Pattern l r)
include p

lemma ripples {a : ∀ i, X i} (b : ∀ (_ : ℕ) i, X i) (y : ℕ → Y) [CompleteSpace Y]
    (h : ∀ n, r (b n) (y n))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, dist (a i) (b n i) < ε) :
    ∃ z, Tendsto y atTop (𝓝 z) ∧ r a z := by
  have hy : CauchySeq y := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (he (ε/3) (by positivity))
    refine ⟨N, fun n hn => lt_of_le_of_lt (le_of_tendsto (p.eye (h n) (h N))
      (Eventually.of_forall fun i => (dist_triangle_left _ _ (a i)).trans
        (add_le_add (hN _ hn i).le (hN _ le_rfl i).le))) (by linarith)⟩
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hy
  refine ⟨z,hz, p.sew fun ε hε => ?_⟩
  obtain ⟨n,h1,h2⟩ := ((he ε hε).and (Metric.tendsto_nhds.mp hz ε hε)).exists
  exact ⟨_,_, h n,h1, (dist_comm ..).trans_lt h2⟩

variable {g : k.Plane → Y}

lemma hovers (hf : CalmFamily f) (hl : ∀ x, r (fun i => f i x) (g x)) :
    Continuous g := continuous_iff_continuousAt.mpr fun x =>
  Metric.tendsto_nhds.mpr fun _ he =>
    (hf x _ (half_pos he)).mono fun y hy =>
      lt_of_le_of_lt (le_of_tendsto (p.eye (hl y) (hl x))
        (Eventually.of_forall fun i => (hy i).le)) (half_lt_self he)

variable [Keel] [QuotientMetricLaws] [∀ i, DiskSpace (X i)] [DiskSpace Y]

lemma walks (hf : CalmFamily f) (hl : ∀ x, r (fun i => f i x) (g x))
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    CalmFamily (fun i => walk a n (f i)) ∧
    ∀ x, r (fun i => walk a n (f i) x) (walk a n g x) :=
  walk_calm _ hf (p.hovers hf hl) p.middle hl ha n

lemma flowings [CompleteSpace Y]
    (hf : ∀ i, Lit (f i)) (ht : ∀ T, ∃ P A, ∀ i, Track (f i) P T A)
    (hl : ∀ x, r (fun i => f i x) (g x)) :
    Lit g ∧
    (∀ t, 0 ≤ t → ∀ x, r (fun i => flow (f i) t x) (flow g t x)) ∧
    ∀ P T A, (∀ i, Track (f i) P T A) → Track g P T A := by
  have hc := initial_calm hf ht
  have both (t) (h : 0 ≤ t) (x) :
      Tendsto (fun n => walk (pace t n) n g x) atTop (𝓝 (flow g t x)) ∧
      r (fun i => flow (f i) t x) (flow g t x) := by
    obtain ⟨P,A,b⟩ := ht (4*(t+1))
    obtain ⟨ev,w⟩ := walk_limit_aux (schedule h).1 (schedule h).2
    have v := (w.const_mul (A * P x ^ 2)).sqrt
    rw [mul_zero, Real.sqrt_zero] at v
    obtain ⟨z,d,e⟩ := p.ripples (a := fun i => flow (f i) t x) _ _
      (fun n => (p.walks hc hl (pace_pos h n) n).2 x)
      (fun ε he => (ev.and (v.eventually_lt_const he)).mono fun n hn i =>
        (dist_comm ..).trans_lt ((Real.le_sqrt_of_sq_le
          ((b i).error ⟨h,by linarith⟩ hn.1.1 n hn.1.2 x)).trans_lt hn.2))
    rw [show flow g t x = z from d.limUnder_eq]
    exact ⟨d,e⟩
  have v t h x := (both t h x).2
  refine ⟨⟨p.hovers hc hl, funext fun x => dist_le_zero.mp ?_, fun t h x => (both t h x).1⟩,
    v, fun P T A b => ⟨?_,?_,?_⟩⟩
  · exact le_of_tendsto (p.eye (v 0 le_rfl x) (hl x))
      (Eventually.of_forall fun i => by rw [(hf i).zero,dist_self])
  · exact fun _ h x y d => le_of_tendsto (p.eye (v _ h.1 x) (v _ h.1 y))
      (Eventually.of_forall fun i => (b i).space h d)
  · exact fun _ _ h h' x => le_of_tendsto (p.eye (v _ h.1 x) (v _ h'.1 x))
      (Eventually.of_forall fun i => (b i).time h h' x)
  · exact fun _ _ h hh n hn x => le_of_tendsto
      ((p.eye ((p.walks hc hl hh.1 n).2 x) (v _ h.1 x)).pow 2)
      (Eventually.of_forall fun i => (b i).error h hh n hn x)

end Pattern

-- Extraction from ambient' (originally here) by way of Interval;
-- cf StateSpace.Beta.WhistleProof, which has also extracted this argument.
lemma _root_.OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Pattern.ambient
    {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)]
    {l : Filter ι} [l.NeBot] {Y : Type*} [MetricSpace Y] [WSpace Y]
    {Z : Type*} [MetricSpace Z]
    (b : ∀ i, X i → Z) (a : Y → Z) (hb : ∀ i, Isometry (b i)) (ha : Isometry a)
    (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, Y)),
      CalmFamily (fun i => u i) →
      TendstoUniformly (fun i => b i ∘ u i) (a ∘ v) l →
      Tendsto (fun i => b i (wCenter (u i))) l (𝓝 (a (wCenter v)))) :
    Pattern l (fun x y => Tendsto (fun i => b i (x i)) l (𝓝 (a y))) := by
  refine ⟨?_, ?_, fun u v q h => hw u v q
    (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp (q.steady hb h))⟩
  · intro x x' y y' hx hx'
    simpa only [fun i => (hb i).dist_eq, ha.dist_eq] using hx.dist hx'
  · intro x y h
    rw [Metric.tendsto_nhds]
    intro ε he
    have he' : 0 < ε/3 := by positivity
    obtain ⟨x',y',c,d,e⟩ := h _ he'
    filter_upwards [Metric.tendsto_nhds.mp c _ he'] with i hi
    refine (dist_triangle4 _ (b i (x' i)) (a y') _).trans_lt ?_
    rw [(hb i).dist_eq, ha.dist_eq, dist_comm y' y]
    linarith [d i]

lemma ambient' [Keel] [QuotientMetricLaws] [∀ i, DiskSpace (X i)] [DiskSpace Y] [CompleteSpace Y]
    [l.NeBot] {Z : Type*} [MetricSpace Z]
    (b : ∀ i, X i → Z) (a : Y → Z) (hb : ∀ i, Isometry (b i)) (ha : Isometry a)
    (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, Y)),
      CalmFamily (fun i => u i) →
      TendstoUniformly (fun i => b i ∘ u i) (a ∘ v) l →
      Tendsto (fun i => b i (wCenter (u i))) l (𝓝 (a (wCenter v))))
    {h : k.Plane → Y}
    (hf : ∀ i, Lit (f i))
    (ht : ∀ T : ℝ, ∃ P A, ∀ i, Track (f i) P T A)
    (hl : ∀ x, Tendsto (fun i => b i (f i x)) l (𝓝 (a (h x)))) :
    Lit h ∧
    TendstoLocallyUniformlyOn
      (fun i => b i ∘ Function.uncurry (flow (f i)))
      (a ∘ Function.uncurry (flow h)) l (cyl k) ∧
    ∀ P T A, (∀ i, Track (f i) P T A) → Track h P T A := by
  have p := Heat.Pattern.ambient (l := l) b a hb ha hw
  obtain ⟨hg,v,e⟩ := p.flowings hf ht hl
  refine ⟨hg, tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr ?_, e⟩
  exact (cyl_calm ht).steady hb (fun z => v _ z.prop.1 _)

lemma ul_pattern {U : Ultrafilter ι} {o : ∀ i, X i} [WSpace (UL U o)]
    (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, UL U o)),
      CalmFamily (fun i => u i) → UL.LimC (fun i => u i) v →
      UL.Lim (fun i => wCenter (u i)) (wCenter v)) :
    Pattern U (UL.Lim (U := U) (o := o)) := by
  refine ⟨fun _ _ _ _ hx hy => hx.dist hy, ?_, fun u v q h => hw u v q (q.ultra h)⟩
  intro x y h
  refine (UL.lim_rep y).congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨x',y',l,d,e⟩ := h _ (half_pos he)
  filter_upwards [((UL.lim_rep y).dist l).eventually_lt_const e] with i hi
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  linarith [dist_triangle_right (UL.rep y i) (x i) (x' i), d i]

end Stability

open Stability

universe u v

lemma Stability.of_prerequisites [Keel] [QuotientMetricLaws] : Stability.{u,v} where
  ordinary l _ _ _ hf ht hl := by
    simpa only [Function.id_comp] using
      ambient' (fun _ => id) id (fun _ => isometry_id) isometry_id
        (fun u v _ h => show Tendsto (fun i => wCenter (u i)) _ _ from
          ((lipschitz_wCenter.continuous.tendsto v).comp
            (ContinuousMap.tendsto_iff_tendstoUniformly.mpr h))) hf ht hl
  ambient _ _ _ _ _ _ _ _ _ b a hb ha hw _ _ hf ht hl :=
    ambient' b a hb ha (fun u v q => hw u v q.uc) hf ht hl
  ultra {k ι X} _ _ _ _ U o _ _ _ hw {f} hf ht := by
    constructor
    · intro x B h
      have q := (initial_calm hf ht).quiet U
      have : PreconnectedSpace k.Plane := by
        cases k
        · exact (inferInstance : PreconnectedSpace ℂ)
        · exact (inferInstance : PreconnectedSpace UpperHalfPlane)
      obtain ⟨g,-,l⟩ := q.exists_limC (o := o) (q.near (x := x) ⟨B,h⟩)
      exact ⟨g,l.point⟩
    intro h hl
    have p := ul_pattern (U := U) (o := o)
      (fun u v q d => hw u v q.uc (fun _ _ h => d h))
    obtain ⟨e,v,m⟩ := p.flowings hf ht hl
    refine ⟨e, fun s hs t htt hc y x hy => ?_, m⟩
    have d := (cyl_calm ht).ultra (U := U) (o := o)
      (h := (cyl k).domRestrict (Function.uncurry (flow h))) (fun z => v _ z.prop.1 _)
    have r : Tendsto (fun i => (⟨(s i,y i),hs i,trivial⟩ : cyl k))
        U (𝓝 (⟨(t,x),htt,trivial⟩ : cyl k)) := tendsto_subtype_rng.mpr (hc.prodMk_nhds hy)
    simpa only [Set.domRestrict_apply, Function.uncurry_apply_pair] using d r

lemma DiskWalkLaws.of_prerequisites [Keel] [QuotientMetricLaws] [Stability.{u,0}] : DiskWalkLaws.{u} where
  rim x _ hr := has_rim x hr
  pace_pos _ ht := Heat.pace_pos ht
  facts k X _ _ _ :=
   { hop_center := fun _ hf _ _ hr _ => hop_center hf hr
     hop_cont := fun _ hf _ => hop_cont hf
     hop_lip := fun _ hf _ => hop_lip hf
     hop_eqv := fun _ hf a ha _ hb he _ => hop_eqv hf a ha a.isometry hb he
     flow_mem := fun _ hf _ hs hw hm _ => hf.flow_mem hs hw hm
     flow_eqv := fun _ hf a ha _ hb he _ => hf.eqv a ha hb he
     stability := by
       intro _ _ _ hf ht hl
       obtain ⟨c,h,-⟩ := Stability.ordinary atTop hf ht hl
       refine ⟨c, fun t h0 => ?_⟩
       rw [← tendstoLocallyUniformlyOn_univ]
       simpa only [Function.comp_def, Function.uncurry_apply_pair] using
         h.comp (g := fun x => (t,x)) (fun _ _ => ⟨h0,trivial⟩) (by fun_prop) }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
