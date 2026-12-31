module

public import OAI.NumberTheory.Langlands.LMS.Sections
public import OAI.NumberTheory.Langlands.LMS.AggregateTransfer
public import OAI.NumberTheory.Langlands.LMS.Controlled.Control
import OAI.NumberTheory.Langlands.LMS.PoolMetric
import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform closure of continuous sections

Assuming the input conditions (rank averages, continuity and boundedness),
deduce distance continuity and squared-distance averages. Hence get
a host disintegration. We define a candidate exact graph, consisting of
all pairs related by that disintegration whose sample family admits
uniform approximation by the input.
The graph is single-valued and complete: an essentially uniformly Cauchy
sequence is actually uniformly Cauchy, by continuity and full support.
Thus we can choose representatives on the graph.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

variable {C : Ac} [Tensor C] [Rows C]
  {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {R : (A : Row C) → S A → ((i : Ω) → L i A) → Prop}
  {A B : Row C} {x y : S A} {f g : ∀ i, L i A}

namespace SectionsInputs

variable (h : SectionsInputs S μ L R)

include h

omit [IsProbabilityMeasure μ] in
lemma continuous_gap (hx : R A x f) (hy : R A y g) :
    Continuous (fun i => gap (f i) (g i)) :=
  (h.continuous_rk hx).sub (h.continuous_rk (h.inf hx hy))

variable [CompactSpace Ω] [OpensMeasurableSpace Ω]

lemma avg_rk (hx : R A x f) :
    Average μ (rk x) (fun i => rk (f i)) :=
  ⟨(h.continuous_rk hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), h.integral_rk hx⟩

lemma avg_gap (hx : R A x f) (hy : R A y g) :
    Average μ (gap x y) (fun i => gap (f i) (g i)) :=
  (h.avg_rk hx).sub (h.avg_rk (h.inf hx hy))

lemma inputs : DisintegrationInputs S μ L R where
  toIsBasicRel := h.toIsBasicRel
  avg_dist_sq hx hy := avg_dist_sq_of_gap (fun t => h.avg_gap hx (h.shift hy t))
    (fun t => h.avg_gap hy (h.shift hx t))
  generates F hF A x := (F.closed A).closure_subset_iff.mpr
    (fun _ hy => hF hy) ((h.dense A) x)

variable [μ.IsOpenPosMeasure]

lemma le (hx : R A x f) (hy : R A y g) (hxy : x ≤ y) (i : Ω) : f i ≤ g i := by
  have e := ((h.avg_gap hx hy).zero_iff (.of_forall fun _ => gap_nonneg ..)).mp
    (gap_eq_zero.mpr hxy)
  have he : (fun i => gap (f i) (g i)) = fun _ => (0 : ℝ) :=
    ((h.continuous_gap hx hy).ae_eq_iff_eq μ continuous_const).mp e
  exact gap_eq_zero.mp (congrFun he i)

private lemma continuous_sqGap (hx : R A x f) (hy : R A y g) :
    Continuous (fun i => sqGap (f i) (g i)) := by
  obtain ⟨t, ht⟩ := ((h.bounded hy).symm.trans (h.bounded hx)).upper
  let k (i : Ω) (s : ℝ) := gap (f i) (shift (g i) s)
  have kc : Continuous (Function.uncurry k) := by
    apply continuous_prod_of_continuous_lipschitzWith' _ 1 _
      (fun s => h.continuous_gap hx (h.shift hy s))
    intro i
    exact (lipschitz_gap_shift (f i) (g i)).weaken (by simp)
  have e i : sqGap (f i) (g i) = 2 * ∫ s in (0 : ℝ)..t, k i s := by
    have hs := sqGap_sub_shift (f i) (g i) t
    rw [sqGap_of_le (h.le hx (h.shift hy t) ht i), sub_zero] at hs
    exact hs
  simp_rw [e]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' kc _ _)

lemma continuous_dist (hx : R A x f) (hy : R A y g) :
    Continuous (fun i => dist (f i) (g i)) := by
  simpa only [Pi.add_apply, ← BTMetric.dist_sq, Real.sqrt_sq dist_nonneg] using
    ((continuous_sqGap h hx hy).add (continuous_sqGap h hy hx)).sqrt

end SectionsInputs

structure SectionHost (S : LMS C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → LMS C) (R : (A : Row C) → S A → ((i : Ω) → L i A) → Prop) where
  d : Disintegration S μ L
  input : SectionsInputs S μ L R
  continuous_dist {A : Row C} {x y : S A} {f g : ∀ i, L i A} :
    R A x f → R A y g → Continuous (fun i => dist (f i) (g i))
  rel {A : Row C} {x : S A} {f : ∀ i, L i A} : R A x f → d.Rel x f

namespace SectionHost

variable (H : SectionHost S μ L R)

structure Graph (x : S A) (f : ∀ i, L i A) : Prop where
  related : H.d.Rel x f
  approx (ε : ℝ) (hε : 0 < ε) : ∃ y g, R A y g ∧ ∀ i, dist (f i) (g i) ≤ ε

lemma graph (hx : R A x f) : H.Graph x f :=
  ⟨H.rel hx, fun _ hε => ⟨_, _, hx, fun _ => by rw [dist_self]; exact hε.le⟩⟩

variable {H}

lemma Graph.op {D : Row C} {z : S B} {k : ∀ i, L i B}
    (hx : H.Graph x f) (hz : H.Graph z k)
    {φ : (S : LMS C) → S A → S B → S D} (hc : Controlled φ)
    (hr : ∀ y g v w, R A y g → R B v w →
      R D (φ S y v) (fun i => φ (L i) (g i) (w i)))
    (hd : H.d.Rel (φ S x z) (fun i => φ (L i) (f i) (k i))) :
    H.Graph (φ S x z) (fun i => φ (L i) (f i) (k i)) := by
  refine ⟨hd, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hc.1
  have hδ : 0 < ε / (K + 1 : ℝ) := by positivity
  obtain ⟨y, g, hy, hg⟩ := hx.approx _ hδ
  obtain ⟨v, w, hv, hw⟩ := hz.approx _ hδ
  refine ⟨_, _, hr y g v w hy hv, fun i => ?_⟩
  calc
    _ ≤ K * dist (f i, k i) (g i, w i) := (hK _).dist_le_mul ..
    _ ≤ (K + 1 : ℝ) * (ε / (K + 1 : ℝ)) := by
      apply mul_le_mul (by linarith) _ dist_nonneg (by positivity)
      rw [Prod.dist_eq]
      exact max_le (hg i) (hw i)
    _ = ε := mul_div_cancel₀ _ (by positivity)

variable (H) in
lemma lattice : IsLatticeRel S L (fun _ => H.Graph) where
  zero A := H.graph (H.input.zero A)
  shift hx r := hx.op hx (.shift _ r)
    (fun _ _ _ _ hy _ => H.input.shift hy r) (hx.related.shift r)
  act e _ _ hx := hx.op hx (.act e)
    (fun _ _ _ _ hy _ => H.input.act e hy) (hx.related.act e)
  sum h _ _ _ _ hx hz := hx.op hz (.sum h)
    (fun _ _ _ _ => H.input.sum h) (hx.related.sum hz.related h)
  mul hx hz := hx.op hz (.mul ..)
    (fun _ _ _ _ => H.input.mul) (hx.related.mul hz.related)
  sup hx hy := hx.op hy (.sup _)
    (fun _ _ _ _ => H.input.sup) (hx.related.sup hy.related)
  inf hx hy := hx.op hy (.inf _)
    (fun _ _ _ _ => H.input.inf) (hx.related.inf hy.related)

lemma Graph.continuous_rk (hx : H.Graph x f) : Continuous (fun i => rk (f i)) := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨y, g, hy, hg⟩ := hx.approx _ (half_pos hε)
  refine ⟨_, H.input.continuous_rk hy, fun i => hu ?_⟩
  refine lt_of_le_of_lt ?_ ((hg i).trans_lt (half_lt_self hε))
  simpa [Real.dist_eq] using BTMetric.abs_rk_sub_le_dist (f i) (g i)

lemma Graph.continuous_dist (hx : H.Graph x f) (hy : H.Graph y g) :
    Continuous (fun i => dist (f i) (g i)) := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨x', f', hx', hf'⟩ := hx.approx (ε / 3) (by positivity)
  obtain ⟨y', g', hy', hg'⟩ := hy.approx (ε / 3) (by positivity)
  refine ⟨_, H.continuous_dist hx' hy', fun i => hu ?_⟩
  exact (dist_dist_dist_le ..).trans_lt ((add_le_add (hf' i) (hg' i)).trans_lt (by linarith))

end SectionHost

end OAI.NumberTheory.Langlands.LMS

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology

lemma Disintegration.exists_new_rep
    {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
    {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
    (d : Disintegration S μ L) (p : ∀ {A}, S A → ∀ i, L i A)
    (h : ∀ {A} (x : S A), d.Rel x (p x)) :
    ∃ d' : Disintegration S μ L, ∀ {A} (x : S A), d'.rep x = p x :=
  ⟨{
    rep := p
    integrable_dist_sq x y := (h x).integrable_dist_sq (h y)
    integral_dist_sq x y := (h x).integral_dist_sq (h y)
    rep_zero A := ((h _).eq_iff (d.rel_zero A)).mp rfl
    rep_shift x t := ((h _).eq_iff ((h x).shift t)).mp rfl
    rep_act e x := ((h _).eq_iff ((h x).act e)).mp rfl
    rep_sum e x y := ((h _).eq_iff ((h x).sum (h y) e)).mp rfl
    rep_mul x y := ((h _).eq_iff ((h x).mul (h y))).mp rfl
    rep_sup x y := ((h _).eq_iff ((h x).sup (h y))).mp rfl
    rep_inf x y := ((h _).eq_iff ((h x).inf (h y))).mp rfl
  }, fun _ => rfl⟩

namespace SectionHost

variable {C : Ac} [Tensor C] [Rows C]
  {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {R : (A : Row C) → S A → ((i : Ω) → L i A) → Prop}
  {A B : Row C} {x y : S A} {f g : ∀ i, L i A}

variable [μ.IsOpenPosMeasure] {H : SectionHost S μ L R}

lemma Graph.bound (hx : H.Graph x f) (hy : H.Graph y g)
    {c : ℝ} (h : ∀ᵐ i ∂μ, dist (f i) (g i) ≤ c) (i : Ω) :
    dist (f i) (g i) ≤ c :=
  (isClosed_le (hx.continuous_dist hy) continuous_const).closure_subset
    ((Measure.dense_of_ae h) i)

lemma Graph.unique (hf : H.Graph x f) (hg : H.Graph x g) : f = g :=
  funext fun i => dist_le_zero.mp (hf.bound hg
    (((hf.related.eq_iff hg.related).mp rfl).mono fun _ hi => dist_le_zero.mpr hi) i)

lemma complete (hx : H.d.Rel x f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y g, H.Graph y g ∧ ∀ᵐ i ∂μ, dist (f i) (g i) ≤ ε) :
    ∃ g, H.Graph x g := by
  obtain ⟨r, -, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y g hy hg using fun n => h _ (hp n)
  have hh n m i : dist (g n i) (g m i) ≤ r n + r m := by
    refine (hy n).bound (hy m) ?_ i
    filter_upwards [hg n, hg m] with j hj hj'
    exact (dist_triangle_left ..).trans (add_le_add hj hj')
  have hc i : CauchySeq (fun n => g n i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨N, fun n hn m hm => (hh n m i).trans_lt
      ((add_lt_add (hN n hn) (hN m hm)).trans_eq (add_halves _))⟩
  choose k hk using fun i => cauchySeq_tendsto_of_complete (hc i)
  refine ⟨k, hx.congr ?_, fun ε hε => ?_⟩
  · filter_upwards [ae_all_iff.mpr hg] with i hi
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (hk i)) ht hi)
  · obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨z, w, hz, hw⟩ := (hy m).approx _ (half_pos hε)
    refine ⟨z, w, hz, fun i => ?_⟩
    have hle : dist (k i) (g m i) ≤ r m := by
      simpa using le_of_tendsto_of_tendsto' ((hk i).dist tendsto_const_nhds)
        (ht.add_const (r m)) (fun n => hh n m i)
    exact (dist_triangle ..).trans
      ((add_le_add (hle.trans hm.le) (hw i)).trans (add_halves _).le)

variable (H)

lemma adapted :
    ∃ d : Disintegration S μ L, (∀ {A} (x : S A), H.d.Rel x (d.rep x)) ∧
      ∀ ⦃A⦄ ⦃x : S A⦄ ⦃f⦄, H.Graph x f → d.rep x = f := by
  have aux (A) (x : S A) :
      ∃ f, H.d.Rel x f ∧ ∀ g, H.Graph x g → f = g := by
    by_cases h : ∃ f, H.Graph x f
    · obtain ⟨f, hf⟩ := h
      exact ⟨f, hf.related, fun _ => hf.unique⟩
    · exact ⟨_, H.d.rel_rep x, fun _ hg => (h ⟨_, hg⟩).elim⟩
  choose p hp hq using aux
  obtain ⟨d, hd⟩ := H.d.exists_new_rep (p _) (hp _)
  exact ⟨d, fun x => by rw [hd]; exact hp _ x,
    fun _ x _ hf => (hd x).trans (hq _ x _ hf)⟩

include H in
lemma sections :
    ∃ s : Sections S μ L, s.GeneratedBy R := by
  obtain ⟨d, hd, he⟩ := H.adapted
  have e {A} (x : S A) f : H.Graph x f ↔ H.Graph x (d.rep x) ∧ d.rep x = f :=
    ⟨fun h => ⟨by rw [he h]; exact h, he h⟩,
      fun ⟨h, h'⟩ => h' ▸ h⟩
  let s : Sections S μ L := {
    toDisintegration := d
    Good x := H.Graph x (d.rep x)
    dense A := by
      apply (H.input.dense A).mono
      rintro _ ⟨_, hx⟩
      exact ((e ..).mp (H.graph hx)).1
    continuous_rk hx := hx.continuous_rk
    continuous_dist hx hy := hx.continuous_dist hy
    isLatticeRel := by
      simp only [← e]
      exact H.lattice
    complete x hx := by
      have ha := complete (H := H) (hd x) (fun ε hε => by
        obtain ⟨y, hy, h⟩ := hx ε hε
        exact ⟨y, _, hy, h⟩)
      obtain ⟨f, hf⟩ := ha
      exact ((e ..).mp hf).1
  }
  refine ⟨s, fun hx => (e ..).mp (H.graph hx), ?_⟩
  intro A x hx ε hε
  change H.Graph x (d.rep x) at hx
  obtain ⟨y, f, hy, hf⟩ := hx.approx ε hε
  refine ⟨y, f, hy, le_of_sq_le_sq ?_ hε.le, hf⟩
  exact ((hd x).avg_dist_sq (H.rel hy)).le (Average.const _)
    (.of_forall fun i => pow_le_pow_left₀ dist_nonneg (hf i) 2)

end SectionHost

universe u v

theorem sections_proof [HaveAggregation.{u,v}] [RelTheory.{max u v}] :
    HaveSections.{u,v} := by
  constructor
  intro C _ _ Ω _ _ _ _ S μ _ _ L R h
  obtain ⟨d, hd⟩ := exists_disintegration.{u,v} h.inputs
  exact SectionHost.sections ⟨d, h, h.continuous_dist, fun hx => hd hx⟩

end OAI.NumberTheory.Langlands.LMS
