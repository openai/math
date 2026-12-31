module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge.Upgrade
import OAI.NumberTheory.Langlands.Meter.Pull
import OAI.NumberTheory.Langlands.Meter.Joint
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# A compactness/recurrence argument for metric gauges

Let r be an edge label in a compact group G, trivialized by unary label u,
and let X be a G-space. Applying u to a point of X gives a label satisfying
the solution condition (transport between copies by r). Any two solutions
commute, and their joint law lives on a single orbit by independence. If on
a fixed event the cells have a definite rank gap, the joint law then lives
on pairs separated in terms of the gap and marginal laws. For fixed law,
this bounds packings by compactness.

Thus solution cells have totally bounded orbits under motions preserving r.
Importantly, we can produce a solution using a split on a larger system,
descend, then pass to yet another system for motions; solution does not
require a split.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge

open MeasureTheory Set Filter
open scoped Topology

variable {G X : Type} [MeasurableSpace G] [MeasurableSpace X]
  {L M L' M' : Type*}
  [Lattice L] [BoundedOrder L] [Ranked L] [Lattice M] [BoundedOrder M] [Ranked M]
  [Lattice L'] [BoundedOrder L'] [Ranked L'] [Lattice M'] [BoundedOrder M'] [Ranked M']

/-- Compatibility of rank maps with cylinders. -/
def Compat (P : IndepPair L L M) (P' : IndepPair L' L' M')
    (f : RankHom L L') (g : RankHom M M') : Prop :=
  (∀ x, g (P.left x) = P'.left (f x)) ∧ (∀ x, g (P.right x) = P'.right (f x))

variable {P : IndepPair L L M} {P' : IndepPair L' L' M'}
  {f : RankHom L L'} {g : RankHom M M'}
  {a : G → X → X} {r : Meter M G} {q : Meter L X} {u : Meter L G}

theorem Compat.solution (h : Compat P P' f g) (hq : Solution a P r q) :
    Solution a P' (r.push g) (q.push f) := by
  have hl : (q.push f).onLeft P' = (q.onLeft P).push g :=
    Meter.ext fun _ _ ↦ (h.1 _).symm
  have hr : (q.push f).onRight P' = (q.onRight P).push g :=
    Meter.ext fun _ _ ↦ (h.2 _).symm
  rw [Solution, hl, hr, ← hq.1.push_prod]
  exact ⟨hq.1.push _, hq.2.push _⟩

theorem Compat.solution_iff [RankCC M] [StandardBorelSpace G] [StandardBorelSpace X]
    (h : Compat P P' f g) (hg : 0 < g.scale) :
    Solution a P' (r.push g) (q.push f) ↔ Solution a P r q := by
  refine ⟨fun hq ↦ ?_, h.solution⟩
  have hl : (q.push f).onLeft P' = (q.onLeft P).push g :=
    Meter.ext fun _ _ ↦ (h.1 _).symm
  have hr : (q.push f).onRight P' = (q.onRight P).push g :=
    Meter.ext fun _ _ ↦ (h.2 _).symm
  rw [Solution, hl, hr] at hq
  have j := Meter.Commute.joint ((Meter.commute_push_iff hg).mp hq.1.commute)
  refine ⟨j, hq.2.measurable, Meter.push_injective hg ?_⟩
  beta_reduce
  rw [Meter.push_map, j.push_prod]; exact hq.2.map_eq

variable [Group G] [TopologicalSpace G]
  [PolishSpace G] [BorelSpace G]
  [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

variable [RankCC M]

theorem Action.solution (ha : Action a) (hL : 0 ≤ rk (⊤ : L)) (hr : Split P r u)
    {x : X} (hq : u.Read q (a · x)) : Solution a P r q := by
  have j := Meter.Commute.joint (Meter.commute_onLeft_onRight u u P)
  have hl : (u.tensor u P).Read (q.onLeft P) (fun g ↦ a g.1 x) :=
    j.left.trans (hq.push (P.leftHom' hL))
  have hk : (u.tensor u P).Read (q.onRight P) (fun g ↦ a g.2 x) :=
    j.right.trans (hq.push (P.rightHom' hL))
  unfold Split at hr
  refine ⟨hr.joint hk, ha.continuous.measurable, ?_⟩
  exact ((hr.prod hk).map _ _).eq hl (Eventually.of_forall fun g ↦ by
    dsimp only
    rw [← ha.mul, inv_mul_cancel_right])

omit [RankCC M] in
theorem commute_recover [IsTopologicalGroup G] {Y : Type*} [MeasurableSpace Y] {m : Meter M Y}
    {ul ur : Meter M G} (hj : ul.Joint ur)
    (hr : (ul.prod ur).Read r (fun x ↦ x.1 * x.2⁻¹))
    (he : m.Commute r) (hm : m.Commute ur) : m.Commute ul := by
  let f (x : G × G) := x.1 * x.2
  have hf : Measurable f := measurable_fst.mul measurable_snd
  have eq : (r.prod ur).map f hf = ul :=
    ((hr.prod hj.right).map _ _).eq hj.left (Eventually.of_forall fun x ↦ inv_mul_cancel_right ..)
  rw [← eq]
  exact (he.prod_right hm (hr.joint hj.right)).map_right f hf

omit [Group G] [TopologicalSpace G]
  [PolishSpace G] [BorelSpace G] [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [RankCC M] in
theorem Solution.commute (hL : 0 < rk (⊤ : L)) {p : Meter L X}
    (hp : Solution a P r p) (hq : Solution a P r q) : p.Commute q := by
  have h := (hp.2.joint hp.1.left).commute.prod_right
    (Meter.commute_onLeft_onRight p q P) hq.1
  apply (Meter.commute_push_iff (f := P.leftHom' hL.le) hL).mp
  rw [Meter.push_leftHom', Meter.push_leftHom']
  exact hq.2.map_eq ▸ h.map_right _ hq.2.measurable

private theorem joint_seq [RankCC L] (p : ℕ → Meter L X)
    (hc : ∀ i j, (p i).Commute (p j)) :
    ∃ w : Meter L (ℕ → X), ∀ i, w.Read (p i) (fun x ↦ x i) := by
  obtain ⟨w, hw⟩ := Meter.exists_pi p hc
  exact ⟨w, fun i => ⟨measurable_pi_apply i, hw i⟩⟩

variable [CompactSpace G]

private theorem isClosed_exists {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CompactSpace β] {p : α → β → Prop} (h : IsClosed {x : α × β | p x.1 x.2}) :
    IsClosed {x | ∃ y, p x y} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext; simp

private theorem pair_orbit (ha : Action a) (hL : 0 ≤ rk (⊤ : L))
    (w : Meter L (X × X))
    (hp : Solution a P r w.fst) (hq : Solution a P r w.snd) :
    ∀ᵐ x ∂w.measure.prod w.measure, ∃ g, x.1 = (a g x.2.1, a g x.2.2) := by
  let t := w.tensor w P
  have j := Meter.Commute.joint (Meter.commute_onLeft_onRight w w P)
  have j' : r.Joint t := by
    have hs (f : RankHom L M) (h1 : r.Commute (w.fst.push f))
        (h2 : r.Commute (w.snd.push f)) : r.Commute (w.push f) := by
      simpa only [← w.joint_fst_snd.push_prod, Meter.prod_fst_snd] using
        h1.prod_right h2 (w.joint_fst_snd.push f)
    apply Meter.Commute.joint
    exact (hs (P.leftHom' hL) (hp.1.left.joint hp.2).commute
      (hq.1.left.joint hq.2).commute).prod_right
      (hs (P.rightHom' hL) hp.1.commute hq.1.commute) j
  rw [← Meter.measure_tensor j, j'.right.measure_eq, ae_map_iff measurable_snd.aemeasurable]
  · have h1 := (j'.right.trans j.left).trans (w.read_fst.push (P.leftHom' hL)) |>.ae_eq
      ((j'.left.prod ((j'.right.trans j.right).trans (w.read_fst.push (P.rightHom' hL)))).trans hp.2)
    have h2 := (j'.right.trans j.left).trans (w.read_snd.push (P.leftHom' hL)) |>.ae_eq
      ((j'.left.prod ((j'.right.trans j.right).trans (w.read_snd.push (P.rightHom' hL)))).trans hq.2)
    filter_upwards [h1, h2] with x h k
    exact ⟨x.1, Prod.ext h k⟩
  · apply IsClosed.measurableSet
    apply isClosed_exists
    apply isClosed_eq (by fun_prop)
    apply Continuous.prodMk
    · exact ha.continuous.comp (continuous_snd.prodMk (by fun_prop))
    · exact ha.continuous.comp (continuous_snd.prodMk (by fun_prop))

private theorem pair_far (ha : Action a) (hL : 0 < rk (⊤ : L))
    [RankCC L] {p q : Meter L X} (hp : Solution a P r p) (hq : Solution a P r q)
    {s U V : Set X} (hs : MeasurableSet s) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : p.measure.real (s \ U) + q.measure.real (sᶜ \ V) < gap (p.cell s) (q.cell s)) :
    ∀ᵐ x ∂(p.prod q).measure, ∃ g, a g x.1 ∈ U ∧ a g x.2 ∈ V := by
  have j := Meter.Commute.joint (hp.commute hL hq)
  have ho := pair_orbit ha hL.le (p.prod q)
    (by rw [j.fst_prod]; exact hp) (by rw [j.snd_prod]; exact hq)
  rw [← Measure.prod_swap] at ho
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable ho)] with x hx
  by_contra! hh
  apply (not_le_of_gt h)
  rw [j.left.cell_eq hs, j.right.cell_eq hs, Meter.gap_cell _ (measurable_fst hs) (measurable_snd hs),
      j.left.measure_eq, j.right.measure_eq]
  simp only [measureReal_def, Measure.map_apply measurable_fst (hs.diff hU),
    Measure.map_apply measurable_snd (hs.compl.diff hV)]
  refine le_trans ?_ (measureReal_union_le (μ := (p.prod q).measure) _ _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hx] with y hy
  obtain ⟨g, he⟩ := hy
  change y = (a g x.1, a g x.2) at he
  subst y
  rintro ⟨h1, h2⟩
  by_cases h' : a g x.1 ∈ U
  · exact .inr ⟨h2, hh g h'⟩
  · exact .inl ⟨h1, h'⟩

omit [PolishSpace G] [BorelSpace G]
  [BorelSpace X] [MeasurableSpace G] [MeasurableSpace X] in
private theorem no_far (ha : Action a) {U V : Set X} (hU : IsCompact U) (hV : IsClosed V)
    (hd : Disjoint U V) (x : ℕ → X)
    (hf : ∀ i j, i < j → ∃ g, a g (x i) ∈ U ∧ a g (x j) ∈ V) : False := by
  obtain ⟨z, _, k, hk, h⟩ := ((isCompact_univ.prod hU).image ha.continuous).tendsto_subseq
    (x := x) (fun i ↦ by
      obtain ⟨g, hg, _⟩ := hf i _ (Nat.lt_succ_self _)
      exact ⟨(g⁻¹, a g (x i)), ⟨trivial, hg⟩, by rw [Function.uncurry_apply_pair,
        ← ha.mul, inv_mul_cancel, ha.one]⟩)
  have hc : IsClosed {p : X × X | ∃ g, a g p.1 ∈ U ∧ a g p.2 ∈ V} :=
    isClosed_exists ((hU.isClosed.preimage (ha.continuous.comp
      (continuous_snd.prodMk continuous_fst.fst))).inter
      (hV.preimage (ha.continuous.comp (continuous_snd.prodMk continuous_fst.snd))))
  obtain ⟨g, hg, hg'⟩ := hc.mem_of_tendsto (h.prodMk_nhds (h.comp (tendsto_add_atTop_nat 1)))
    (Eventually.of_forall fun n ↦ hf _ _ (hk (Nat.lt_succ_self n)))
  exact disjoint_left.mp hd hg hg'

/-- Cells of a fixed event range in a precompact set across all solutions of a fixed law. -/
theorem Action.precompact [MetricSpace L] [RankMetric L] [RankCC L]
    (ha : Action a) (hL : 0 < rk (⊤ : L)) (P : IndepPair L L M)
    (r : Meter M G) (μ : Measure X) [IsFiniteMeasure μ] (s : Set X) :
    TotallyBounded {z | ∃ q : Meter L X, Solution a P r q ∧ q.measure = μ ∧ q.cell s = z} := by
  cases subsingleton_or_nontrivial L
  · exact (Set.Subsingleton.finite Set.subsingleton_of_subsingleton).totallyBounded
  by_cases hs : MeasurableSet s
  swap
  · apply (Set.finite_singleton ⊥).totallyBounded.subset
    rintro _ ⟨q, -, -, rfl⟩
    exact q.cell_not_meas hs
  rw [Metric.totallyBounded_iff]
  intro ε hε
  by_contra! hh
  simp only [not_subset, mem_iUnion₂, Metric.mem_ball, not_exists, not_lt] at hh
  obtain ⟨c, hc⟩ := seq_of_forall_finite_exists hh
  choose q hq hm hqc using fun n ↦ (hc n).1
  obtain ⟨w, hw⟩ := joint_seq q (fun i j ↦ (hq i).commute hL (hq j))
  have he : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨U, us, hU, hu⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top μ _) he
  obtain ⟨V, vs, hV, hv⟩ := hs.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) he
  have h : ∀ᵐ x ∂w.measure, ∀ i j : ℕ, i < j → ∃ g, a g (x i) ∈ U ∧ a g (x j) ∈ V := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun hij ↦ ?_
    refine ((hw i).prod (hw j)).ae (pair_far ha hL (hq i) (hq j) hs hU.measurableSet
      hV.measurableSet ?_)
    have hd := (hc j).2 (c i) (mem_image_of_mem c hij)
    have hr := (q i).measureReal_apply hs
    have hr' := (q j).measureReal_apply hs
    rw [dist_eq_rdist, rdist, ← hqc, ← hqc, gap, gap, inf_comm] at hd
    rw [hm] at hr hr'
    rw [hm, hm, gap, measureReal_def, measureReal_def]
    linarith [ENNReal.toReal_lt_of_lt_ofReal hu, ENNReal.toReal_lt_of_lt_ofReal hv]
  obtain ⟨x, hx⟩ := h.exists
  exact no_far ha hU hV.isClosed (disjoint_compl_right.mono us vs) x hx

variable [MetricSpace L] [RankMetric L] [MetricSpace L'] [RankMetric L']

omit [CompactSpace G] [RankCC M] [PolishSpace G] [BorelSpace G] in
theorem Upgrade.preimage {c w : Set L'} (h : Upgrade P' (r.push g) c w)
    (hc : Compat P P' f g) : Upgrade P r (f ⁻¹' c) (f ⁻¹' w) := by
  refine ⟨h.corePart.preimage f, h.warmPart.preimage f, preimage_mono h.sub, ?_⟩
  intro X _ _ _ _ a q ha hq hcell
  exact h.cells ha (hc.solution hq) hcell

omit [CompactSpace G] in
theorem Upgrade.image [RankCC L] {c w : Set L} (h : Upgrade P r c w)
    (hc : Compat P P' f g) (hf : f.scale = 1) (hg : g.scale = 1) :
    Upgrade P' (r.push g) (f '' c) (f '' w) := by
  refine ⟨h.corePart.image hf, h.warmPart.image hf, image_mono h.sub, ?_⟩
  intro X _ _ _ _ a q ha hq hcell
  obtain ⟨q, rfl⟩ := Meter.exists_push (m := q) (f := f) (by simp [hf])
    (fun s _ ↦ image_subset_range _ _ (hcell s))
  intro t
  refine ⟨q.cell t, h.cells ha ((hc.solution_iff (by simp [hg])).mp hq) ?_ t, rfl⟩
  intro s
  obtain ⟨z, hz, he⟩ := hcell s
  have : z = q.cell s := f.injective (by simp [hf]) he
  rwa [← this]

omit [RankCC M] in
theorem upgrade_warm [RankCC L'] [RankCC M']
    {ι : Type*} {f : ι → RankHom L L'} {g : ι → RankHom M M'}
    (hL : 0 < rk (⊤ : L'))
    (hc : ∀ i, Compat P P' (f i) (g i))
    (hf : ∀ i, (f i).scale = 1)
    (hfix : ∀ (i j : ι) t, g i (r.cell t) = g j (r.cell t)) :
    Upgrade P r univ (warm f) := by
  refine ⟨part_univ, part_warm hf, subset_univ _, ?_⟩
  intro X _ _ _ _ a q ha hq _ s
  cases isEmpty_or_nonempty ι with
  | inl => exact (Set.finite_range _).totallyBounded
  | inr h =>
    obtain ⟨i₀⟩ := h
    refine (ha.precompact hL P' (r.push (g i₀)) q.measure s).subset ?_
    rintro _ ⟨i, rfl⟩
    have he : r.push (g i₀) = r.push (g i) := Meter.ext fun t _ ↦ hfix _ _ _
    rw [he]
    exact ⟨_, (hc i).solution hq, by simp [Meter.measure_push, hf], rfl⟩
end OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge

open Set MeasureTheory Filter

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]

/-- Read the finer label if the observation is injective almost surely. -/
theorem cells_of_inj {A B : Type}
    [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [MeasurableSpace.CountablySeparated B]
    {m : Meter L A} {n : Meter L B} {f : A → B}
    (hr : m.Read n f)
    (hi : ∀ᵐ a ∂m.measure, ∀ b, f a = f b → a = b)
    {p : Set L} (h : Cells p n) : Cells p m := by
  intro s
  by_cases hs : MeasurableSet s
  swap
  · rw [m.cell_not_meas hs, ← n.cell_empty]
    exact h _
  obtain ⟨t, st, ht, ht'⟩ := exists_measurable_superset_of_null hi
  have ie {a b} (ha : a ∉ t) (e : f a = f b) : a = b := by
    by_contra h
    exact ha (st (fun q ↦ h (q b e)))
  have hx := (hs.diff ht).image_of_measurable_injOn hr.measurable (fun _ ha _ _ ↦ ie ha.2)
  suffices m.cell s = n.cell (f '' (s \ t)) by rw [this]; exact h _
  rw [hr.cell_eq hx, m.cell_eq_iff hs (hr.measurable hx)]
  filter_upwards [compl_mem_ae_iff.mpr ht'] with a ha
  exact propext ⟨fun h ↦ ⟨a, ⟨h, ha⟩, rfl⟩, fun ⟨_, hb, e⟩ ↦ ie ha e.symm ▸ hb.1⟩

variable [MetricSpace L] [RankMetric L]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [TopologicalSpace V] [LocallyCompactSpace V]

noncomputable def Action.onCost {a : G → V → V} (ha : Action a)
    (g : G) (x : C(V, ℝ)) : C(V, ℝ) :=
  ⟨fun z ↦ x (a g⁻¹ z), x.continuous.comp
    (ha.continuous.comp (continuous_const.prodMk continuous_id))⟩

theorem Action.costAction {a : G → V → V} (ha : Action a) : Action ha.onCost := by
  refine ⟨ContinuousMap.continuous_of_continuous_uncurry _ ?_, ?_, ?_⟩
  · exact continuous_fst.snd.eval
      (ha.continuous.comp (continuous_fst.fst.inv.prodMk continuous_snd))
  · intro x; ext z
    simp [Action.onCost, ha.one]
  · intro g g' x; ext z
    simp [Action.onCost, ha.mul]

variable [PolishSpace V] [MeasurableSpace C(V, ℝ)] [BorelSpace C(V, ℝ)]
  [MeasurableSpace V] [BorelSpace V]
  {Y : Type} [MeasurableSpace Y]

theorem measurable_observe {p : Y → V} (hp : Measurable p) :
    Measurable (fun z : Y × C(V, ℝ) ↦ z.2 (p z.1)) :=
  continuous_eval.measurable.comp (measurable_snd.prodMk (hp.comp measurable_fst))

variable [StandardBorelSpace Y]

theorem Part.cells_score {core : Set L} (h : Part core)
    {n : Meter L (Y × C(V, ℝ))} (hy : Cells core n.fst)
    {I : Type} [Countable I] {v : I → Y → V}
    (hv : ∀ i, Measurable (v i))
    (hd : ∀ᵐ y ∂n.fst.measure, DenseRange (v · y))
    (hs : ∀ i, Cells core (n.map _ (measurable_observe (hv i)))) :
    Cells core n := by
  let u (z : Y × C(V, ℝ)) := (z.1, fun i ↦ z.2 (v i z.1))
  have um : Measurable u :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦ measurable_observe (hv i))
  have un := n.read_map u um
  apply cells_of_inj un
  · filter_upwards [n.read_fst.ae hd]
    rintro ⟨y, p⟩ hd ⟨y', p'⟩ he
    have : y = y' := congrArg Prod.fst he
    subst y'
    refine Prod.ext rfl (ContinuousMap.coe_injective ?_)
    exact hd.equalizer p.continuous p'.continuous (congrArg Prod.snd he)
  · apply h.cells_prod
    · rwa [un.fst.eq n.read_fst (Eventually.of_forall fun _ ↦ rfl)]
    · apply h.cells_pi
      intro i
      rw [← (un.snd.map _ (measurable_pi_apply i)).map_eq]
      exact hs i

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge
