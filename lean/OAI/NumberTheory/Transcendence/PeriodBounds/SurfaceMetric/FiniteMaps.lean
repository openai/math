module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RegularCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Coordinates
import OAI.NumberTheory.Transcendence.Arcs.Surface.Riemann
import OAI.NumberTheory.Transcendence.Analytic.Manifold
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.DiscreteSubset

/-!
# Local analysis and finite holomorphic maps

For the `Hull` abstraction; e.g. supports the covering convention
of *Arithmetic estimates* §C. Proper holomorphic maps are coverings outside a discrete
set of branch values (including the values of any constant components).
Their generic fiber cardinality (on a connected target) equals the
`fiberDegree` of the map. This also works without `FiniteHol` since a
fiber containing a constant component has `ncard` zero.
We also show deck transformations in `FiniteHol` are holomorphic
and (for compact surfaces) finite in number.

Compare OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Geometry.BranchProof for the compact algebraic setting;
we adapt some of the arguments here, with somewhat different goals (generic
fiber cardinality rather than a refined degree count with multiplicities).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
namespace FiniteSurfaceMaps

open Topology Set Filter
open SurfaceEnergy.MeromorphicJets

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
  {p : T → S} {x : T}

/-! ### Cancellation for local coordinates -/

omit [IsSurface S] in
private lemma post (hp : HolAt p x) (hj : ∃ u ∈ 𝓝 x, InjOn p u)
    (d : Tile S) (hx : p x ∈ d.target) :
    ∃ c : Tile T, x ∈ c.target ∧ ⇑c.symm = d.symm ∘ p := by
  rcases hj with ⟨u, hu, hj⟩
  exact Coord.tile ⟨(d.hol_symm hx).comp x hp, _,
    inter_mem hu (hp.continuousAt (d.open_target.mem_nhds hx)),
    d.symm.injOn.comp (hj.mono inter_subset_left) (fun _ h => h.2)⟩

omit [IsSurface U] in
lemma holAt_cancel {f : U → T} {a : U} (hf : ContinuousAt f a) (hp : HolAt p (f a))
    (hj : ∃ u ∈ 𝓝 (f a), InjOn p u) (h : HolAt (p ∘ f) a) : HolAt f a := by
  obtain ⟨d, hx⟩ : ∃ d : Tile S, p (f a) ∈ d.target := ⟨_, Tile.mem_here _⟩
  obtain ⟨c, ha, ce⟩ := post hp hj d hx
  rw [c.holAt_target hf ha, ce]
  exact (d.hol_symm hx).comp (f := p ∘ f) a h

omit [IsSurface S] in
lemma deriv_ne {c : Tile T} {d : Tile S} {z : ℂ} (hp : HolAt p (c z)) (hz : z ∈ c.source)
    (hx : p (c z) ∈ d.target) (hj : ∃ u ∈ 𝓝 (c z), InjOn p u) :
    deriv (d.symm ∘ p ∘ c) z ≠ 0 := by
  obtain ⟨e, he, eq⟩ := post hp hj d hx
  rw [← Function.comp_assoc, ← eq]
  exact c.deriv_change_ne e hz he

omit [IsSurface U] in
lemma hol_cancel {f : U → T} (hp : Hol p) (hl : IsLocalHomeomorph p) (hf : Continuous f)
    (h : Hol (p ∘ f)) : Hol f := by
  intro a
  obtain ⟨u, ho, ha, hj⟩ := hl.isLocallyInjective (f a)
  exact holAt_cancel hf.continuousAt (hp _) ⟨u, ho.mem_nhds ha, hj⟩ (h _)

/-! ### Local monomial form -/

omit [IsSurface S] in
/-- Compare `mult_normal_form`, `power_form` of OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Geometry.BranchProof
(for their curves); also use Arcs' branch chart. -/
lemma power (hp : HolAt p x) (hm : ¬ ∀ᶠ y in 𝓝 x, p y = p x) (c : Tile S)
    (hc : 0 ∈ c.source) (he : p x = c 0) :
    ∃ (n : ℕ) (d : Tile T), 0 < n ∧ 0 ∈ d.source ∧ d 0 = x ∧
      ∀ z ∈ d.source, z^n ∈ c.source ∧ p (d z) = c (z^n) := by
  obtain ⟨a, ha, rfl⟩ := Tile.exists_center x
  have mt : p (a 0) ∈ c.target := he ▸ c.map_source hc
  have cnt := (hp.comp _ (a.hol ha)).continuousAt
  let f := c.symm ∘ p ∘ a
  have f0 : f 0 = 0 := by simp [f, he, hc]
  have hf : AnalyticAt ℂ f 0 := a.analytic c ha hp mt
  have goal : ∀ᶠ z in 𝓝 (0 : ℂ), p (a z) ∈ c.target :=
    cnt.eventually (c.open_target.eventually_mem mt)
  have hn : analyticOrderAt (deriv f) 0 + 1 ≠ ⊤ := by
    rw [hf.analyticOrderAt_deriv_add_one, Ne, analyticOrderAt_eq_top]
    intro h
    apply hm
    rw [← a.map_nhds_eq ha, eventually_map]
    exact (goal.and h).mono fun _ h => c.symm.injOn h.1 mt (sub_eq_zero.mp h.2)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hn
  have pn : 0 < n := by
    have : (0 : ℕ∞) < n := hn ▸ by positivity
    exact_mod_cast this
  obtain ⟨e, es, e0, an, heq⟩ := Arcs.Surface.Riemann.branch_chart hf pn hn.symm
  simp only [f0, sub_zero] at heq
  have et : 0 ∈ e.target := e0 ▸ e.map_source es
  have ei : e.symm 0 = 0 := (congrArg e.symm e0.symm).trans (e.left_inv es)
  have t : Tendsto e.symm (𝓝 0) (𝓝 0) := (e.symm.continuousAt et).tendsto.trans_eq
    (congrArg nhds ei)
  have han : AnalyticAt ℂ e.symm 0 := e0 ▸ Arcs.Surface.Riemann.analytic_symm es an
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.target ∧ e.symm z ∈ a.source ∧
      HolAt (a ∘ e.symm) z ∧ z^n ∈ c.source ∧ p (a (e.symm z)) = c (z^n) := by
    filter_upwards [e.open_target.eventually_mem et, t.eventually (a.open_source.eventually_mem ha),
      han.eventually_analyticAt, t.eventually goal, t.eventually heq] with z ze za h zt eq
    rw [e.right_inv ze] at eq
    rw [← eq]
    exact ⟨ze, za, (a.hol za).comp z (holAt_iff_analyticAt.mpr h), c.map_target zt, (c.right_inv zt).symm⟩
  obtain ⟨s, hs, op, zs⟩ := mem_nhds_iff.mp near
  have i : InjOn (a ∘ e.symm) s :=
    a.injOn.comp (e.symm.injOn.mono fun _ z => (hs z).1) fun _ z => (hs z).2.1
  exact ⟨n, Tile.ofInjOn _ _ op i (fun _ z => (hs z).2.2.1),
    pn, zs, congrArg a ei, fun _ z => (hs z).2.2.2⟩

@[expose] def Sharp {A B : Type} [TopologicalSpace A] (f : A → B) (a : A) :=
  ∃ u ∈ 𝓝 a, InjOn f u

@[expose] def Still {A B : Type} [TopologicalSpace A] (f : A → B) (a : A) :=
  ∀ᶠ b in 𝓝 a, f b = f a

lemma isolated (hp : HolAt p x) (hm : ¬Still p x) :
    ∀ᶠ y in 𝓝[≠] x, p y ≠ p x ∧ Sharp p y := by
  obtain ⟨c, hc, cx⟩ := Tile.exists_center (p x)
  obtain ⟨n, d, pn, hd, rfl, eq⟩ := power hp hm c hc cx.symm
  rw [← map_punct _ hd, eventually_map]
  filter_upwards [(d.open_source.eventually_mem hd).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz (ne : z ≠ 0)
  refine ⟨?_, ?_⟩
  · rw [(eq z hz).2, ← cx]
    exact fun e => pow_ne_zero n ne (c.injOn (eq z hz).1 hc e)
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ᶠ w : ℂ in 𝓝 z, g (w ^ n) = w :=
    ⟨_, (hasStrictDerivAt_pow n z).eventually_left_inverse
      (mul_ne_zero (by exact_mod_cast pn.ne') (pow_ne_zero _ ne))⟩
  have l : ∀ᶠ y in 𝓝 (d z), (d ∘ g ∘ c.symm) (p y) = y := by
    rw [← d.map_nhds_eq hz, eventually_map]
    filter_upwards [d.open_source.eventually_mem hz, hg] with w hw h
    simp [(eq w hw).2, (eq w hw).1, h]
  exact ⟨_, l, LeftInvOn.injOn (f₁' := d ∘ g ∘ c.symm) (fun _ => id)⟩

/-! ### Identity principle -/

-- As in W.Geometry.BranchProof (`dichotomy`).
lemma dichotomy {q : T → S} (hp : HolAt p x) (hq : HolAt q x) :
    p =ᶠ[𝓝 x] q ∨ ∀ᶠ y in 𝓝[≠] x, p y ≠ q y := by
  by_cases h : p x = q x
  swap
  · right
    refine eventually_nhdsWithin_of_eventually_nhds (not_frequently.mp fun e => h ?_)
    exact tendsto_nhds_unique_of_frequently_eq hp.continuousAt hq.continuousAt e
  obtain ⟨c, hc, rfl⟩ := Tile.exists_center x
  obtain ⟨d, dp⟩ : ∃ d : Tile S, p (c 0) ∈ d.target := ⟨_, Tile.mem_here _⟩
  have dq := h ▸ dp
  rcases (c.analytic d hc hp dp).eventually_eq_or_eventually_ne
      (c.analytic d hc hq dq) with e|e
  · left
    rw [Filter.EventuallyEq, ← c.map_nhds_eq hc, eventually_map]
    filter_upwards [e, (hp.comp _ (c.hol hc)).continuousAt.eventually
      (d.open_target.eventually_mem dp), (hq.comp _ (c.hol hc)).continuousAt.eventually
      (d.open_target.eventually_mem dq)] with z ez pz qz
    exact d.symm.injOn pz qz ez
  · right
    rw [← map_punct _ hc, eventually_map]
    exact e.mono fun _ ne eq => ne (congrArg d.symm eq)

lemma continues {q : T → S} (hp : Hol p) (hq : Hol q) :
    IsLocallyConstant fun x => p =ᶠ[𝓝 x] q := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases h : p =ᶠ[𝓝 x] q
  · exact h.eventually_nhds.mono fun _ hy => propext (iff_of_true hy h)
  have iso := (dichotomy (hp x) (hq x)).resolve_left h
  filter_upwards [eventually_nhdsWithin_iff.mp iso] with y hy
  by_cases e : y = x
  · rw [e]
  exact propext (iff_of_false (fun k => hy e k.self_of_nhds) h)

/-! ### Branch values -/

lemma regular_near (hp : Hol p) (hp' : IsProperMap p) (s : S) :
    ∀ᶠ t in 𝓝[≠] s, t ∉ branchValues p := by
  have h := hp'.isClosedMap.eventually_nhds_fiber (p := fun x => p x ≠ s → Sharp p x) s (by
    rintro x (rfl : p x = s)
    by_cases hm : Still p x
    · exact hm.mono fun _ e ne => (ne e).elim
    · have h := eventually_nhdsWithin_iff.mp (isolated (hp _) hm)
      filter_upwards [h] with y hy
      exact fun ne => (hy (fun e => ne (congrArg p e))).2)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ne
  rintro ⟨x, h, rfl⟩
  exact h (ht x rfl ne)

lemma closed_branch (hp : Hol p) (hp' : IsProperMap p) :
    IsClosed (branchValues p) ∧ IsDiscrete (branchValues p) := by
  rw [← compl_mem_codiscrete_iff, mem_codiscrete]
  simp_rw [disjoint_principal_right, compl_compl]
  exact regular_near hp hp'

lemma local_homeo (hp : Hol p) :
    IsLocalHomeomorphOn p (p ⁻¹' (branchValues p)ᶜ) := by
  apply IsLocalHomeomorphOn.mk
  intro x hx
  have sharp : Sharp p x := by
    by_contra h
    exact hx ⟨x, h, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Tile S, p x ∈ d.target := ⟨_, Tile.mem_here _⟩
  obtain ⟨c, hc, ec⟩ := post (hp x) sharp d hd
  have xc : x ∈ (c.symm.trans d.toOpenPartialHomeomorph).source :=
    ⟨hc, show c.symm x ∈ d.source by rw [ec]; exact d.map_target hd⟩
  refine ⟨(c.symm.trans d.toOpenPartialHomeomorph).restr (p ⁻¹' d.target),
    ⟨xc, mem_interior_iff_mem_nhds.mpr ((hp x).continuousAt (d.open_target.mem_nhds hd))⟩, ?_⟩
  intro y hy
  change p y = d (c.symm y)
  rw [ec]
  exact (d.right_inv (show y ∈ _ from interior_subset hy.2)).symm

lemma finite_regular (hp : Hol p) (hp' : IsProperMap p) {s} (hs : s ∉ branchValues p) :
    (p ⁻¹' {s}).Finite := by
  refine (hp'.isCompact_preimage isCompact_singleton).finite ?_
  refine ((local_homeo hp).mono
    (preimage_mono (singleton_subset_iff.mpr hs))).isDiscrete_of_image ?_
  exact ((finite_singleton s).subset (image_preimage_subset ..)).isDiscrete

lemma cover_on (hp : Hol p) (hp' : IsProperMap p) : IsCoveringMapOn p (branchValues p)ᶜ := by
  exact hp'.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun _ h => finite_regular hp hp' h) (local_homeo hp)

/-! ### Counting regular fibers -/

section
variable {A : Set S}
private local instance : Analytic.Plots S := Analytic.Plots.ofManifold ℂ S
private local instance : Analytic.CManifold S := (Analytic.Plots.atlasOK ℂ S).cManifold

private lemma pos (x : S) : 0 < Analytic.cdim x := by
  rw [((Analytic.Plots.atlasOK ℂ S).pureDim x).cdim_eq, Module.finrank_self]
  decide

lemma removal {B : Type} [TopologicalSpace B] {f : B → S}
    (hf : IsInducing f) (h : (range f)ᶜ.Countable) :
    DenseRange f ∧ (ConnectedSpace B ↔ ConnectedSpace S) := by
  obtain ⟨d, c, -⟩ := Analytic.paths_removal pos (⟨f, hf.continuous⟩ : C(B, S)) hf h
  exact ⟨d, c⟩

lemma dense (h : A.Countable) : Dense Aᶜ := by
  rw [← Subtype.range_val (s := Aᶜ)]
  exact (removal .subtypeVal (by simpa only [Subtype.range_val, compl_compl])).1

lemma disk {x : S} {u : Set S} (hu : u ∈ 𝓝 x) (h : Aᶜ.Countable) :
    ∃ v ∈ 𝓝 x, v ⊆ u ∧ IsSimplyConnected v ∧ IsPathConnected (v ∩ A) :=
  Analytic.exists_good_disk (pos x) hu h
end

lemma countable (hp : Hol p) (hp' : IsProperMap p) : (branchValues p).Countable := by
  have := isDiscrete_iff_discreteTopology.mp (closed_branch hp hp').2
  exact countable_coe_iff.mp countable_of_Lindelof_of_discrete

private lemma constant_count [PreconnectedSpace S] (hp : Hol p) (hp' : IsProperMap p) {s t}
    (hs : s ∉ branchValues p) (ht : t ∉ branchValues p) :
    (p ⁻¹' {s}).ncard = (p ⁻¹' {t}).ncard := by
  have : ConnectedSpace S := ⟨⟨s⟩⟩
  have : ConnectedSpace ↥((branchValues p)ᶜ) := (removal .subtypeVal (by
    simpa only [Subtype.range_val, compl_compl] using countable hp hp')).2.mpr inferInstance
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have := (closed_branch hp hp').1.isOpen_compl.locallyPathConnectedSpace
  have : PathConnectedSpace ↥((branchValues p)ᶜ) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact DeckQuotients.ncard_on (cover_on hp hp') hs ht

omit [IsSurface S] [TopologicalSpace S] [ChartedSpace ℂ S] in
lemma moving (fin : (p ⁻¹' {p x}).Finite) : ¬Still p x := by
  intro st
  have a : ∀ᶠ y in 𝓝[≠] x, p y ≠ p x :=
    nhdsNE_le_cofinite x (show (p ⁻¹' {p x})ᶜ ∈ cofinite by simpa)
  have := punct x
  obtain ⟨y, h, k⟩ := (a.and (st.filter_mono nhdsWithin_le_nhds)).exists
  exact h k

lemma maximum [PreconnectedSpace S] (hp : Hol p) (hp' : IsProperMap p) {s}
    (hs : s ∉ branchValues p) (r : S) : (p ⁻¹' {r}).ncard ≤ (p ⁻¹' {s}).ncard := by
  by_cases fin : (p ⁻¹' {r}).Finite
  swap
  · rw [(not_finite.mp fin).ncard]; exact Nat.zero_le _
  -- Separate the fiber, move to a nearby regular value, then use covering theory.
  -- Compare W.Geometry.BranchProof's more precise cluster counts (there, at
  -- a ramification value of a map between compact algebraic curves).
  have := fin.to_subtype
  obtain ⟨u, hu, dis⟩ := fin.t2_separation
  have get : ∀ᶠ t in 𝓝 r, ∀ x : p ⁻¹' {r}, t ∈ p '' u x := by
    apply eventually_all.mpr
    rintro ⟨x, rfl : p x = _⟩
    rw [← (HolAt.constant_or_open (hp x)).resolve_left (moving fin)]
    exact image_mem_map ((hu x).2.mem_nhds (hu x).1)
  have := punct r
  obtain ⟨t, ht, kt⟩ := ((regular_near hp hp' r).and (get.filter_mono nhdsWithin_le_nhds)).exists
  choose w wu pw using kt
  have := (finite_regular hp hp' ht).to_subtype
  rw [constant_count hp hp' hs ht, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun x => ⟨w x, pw x⟩) ?_
  intro x y h
  ext
  by_contra ne
  exact dis x.prop y.prop ne |>.notMem_of_mem_left (wu x)
    ((show w x = w y from congrArg Subtype.val h) ▸ wu y)

lemma regular_degree [PreconnectedSpace S] (hp : Hol p) (hp' : IsProperMap p) {s}
    (hs : s ∉ branchValues p) : (p ⁻¹' {s}).ncard = fiberDegree p := by
  have : Nonempty S := ⟨s⟩
  exact (ciSup_eq_of_forall_le_of_forall_lt_exists_gt (maximum hp hp' hs) (fun _ h => ⟨s, h⟩)).symm

end FiniteSurfaceMaps
namespace FiniteHol

open Topology Set Filter FiniteSurfaceMaps

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
  {p : T → S} {q : U → T}

omit [IsSurface S] [IsSurface T] [IsSurface U] in
lemma comp (hp : FiniteHol p) (hq : FiniteHol q) : FiniteHol (p ∘ q) :=
  ⟨hp.hol.comp hq.hol, hp.proper.comp hq.proper, fun s =>
    (hp.finite s).preimage' (fun t _ => hq.finite t)⟩

lemma isOpenMap (hp : FiniteHol p) : IsOpenMap p :=
  isOpenMap_iff_nhds_le.mpr fun x =>
    ((HolAt.constant_or_open (hp.hol x)).resolve_left (moving (hp.finite _))).ge

lemma surj [PreconnectedSpace S] [Nonempty T] (hp : FiniteHol p) : Function.Surjective p :=
  range_eq_univ.mp (IsClopen.eq_univ ⟨hp.proper.isClosedMap.isClosed_range, hp.isOpenMap.isOpen_range⟩
    (range_nonempty p))

lemma cover (hp : FiniteHol p) : IsCoveringMapOn p (branchValues p)ᶜ :=
  cover_on hp.hol hp.proper

lemma countable_branch (hp : FiniteHol p) : (branchValues p).Countable :=
  FiniteSurfaceMaps.countable hp.hol hp.proper

variable [PreconnectedSpace S]

lemma ncard (hp : FiniteHol p) {s} (hs : s ∉ branchValues p) :
    (p ⁻¹' {s}).ncard = fiberDegree p :=
  regular_degree hp.hol hp.proper hs

lemma ncard_le (hp : FiniteHol p) (s) : (p ⁻¹' {s}).ncard ≤ fiberDegree p := by
  have : Nonempty S := ⟨s⟩
  obtain ⟨t, ht⟩ := (FiniteSurfaceMaps.dense hp.countable_branch).nonempty
  exact (maximum hp.hol hp.proper ht s).trans_eq (hp.ncard ht)

lemma degree_pos [Nonempty T] (hp : FiniteHol p) : 0 < fiberDegree p := by
  obtain ⟨x⟩ := (inferInstance : Nonempty T)
  exact lt_of_lt_of_le ((ncard_pos (hp.finite (p x))).mpr ⟨x, rfl⟩) (hp.ncard_le _)

lemma degree_comp [PreconnectedSpace T] (hp : FiniteHol p) (hq : FiniteHol q) :
    fiberDegree (p ∘ q) = fiberDegree p * fiberDegree q := by
  cases isEmpty_or_nonempty S
  · simp [fiberDegree]
  have h := hp.comp hq
  obtain ⟨s, hs⟩ := (FiniteSurfaceMaps.dense (h.countable_branch.union
    (hp.countable_branch.union (hq.countable_branch.image p)))).nonempty
  have hq' (y : p ⁻¹' {s}) : Nat.card ↥(q ⁻¹' {y.val}) = fiberDegree q :=
    (Nat.card_coe_set_eq _).trans (hq.ncard (fun hy => hs (.inr (.inr ⟨y, hy, y.prop⟩))))
  rw [← h.ncard (s := s) (fun e => hs (.inl e)), ← hp.ncard (s := s) (fun e => hs (.inr (.inl e))),
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let e : ((y : p ⁻¹' {s}) × ↥(q ⁻¹' {y.val})) ≃ ↥((p ∘ q) ⁻¹' {s}) :=
    Equiv.sigmaSubtypeFiberEquivSubtype q (fun _ => Iff.rfl)
  let := (hp.finite s).fintype
  have (y : p ⁻¹' {s}) := (hq.finite y).to_subtype
  rw [← Nat.card_congr e, Nat.card_sigma]
  simp_rw [hq']
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

omit [PreconnectedSpace S] in
lemma of_nonconstant [PreconnectedSpace T] (hp : Hol p) (hp' : IsProperMap p)
    (hn : ∃ x y, p x ≠ p y) : FiniteHol p := by
  refine ⟨hp, hp', fun s => (hp'.isCompact_preimage isCompact_singleton).finite ?_⟩
  have h : Hol (fun _ : T => s) := contMDiff_const
  have ne (x : T) : ¬ p =ᶠ[𝓝 x] (fun _ => s) := by
    intro e
    have eq (y) : p y = s :=
      (((continues hp h).apply_eq_of_preconnectedSpace x y).mp e).self_of_nhds
    obtain ⟨a, b, n⟩ := hn
    exact n ((eq a).trans (eq b).symm)
  suffices (p ⁻¹' {s})ᶜ ∈ codiscrete T from (compl_mem_codiscrete_iff.mp this).2
  rw [mem_codiscrete]
  simp_rw [disjoint_principal_right, compl_compl]
  exact fun x => (dichotomy (hp x) (h x)).resolve_left (ne x)

end FiniteHol

namespace FiniteSurfaceMaps

open Topology Set Filter
open SurfaceEnergy.MeromorphicJets

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
  {p : T → S} {x : T}

/-! ### Removal and lifting -/

lemma removable (hc : ContinuousAt p x) (hp : ∀ᶠ y in 𝓝[≠] x, HolAt p y) :
    HolAt p x := by
  obtain ⟨c, hz, rfl⟩ := Tile.exists_center x
  obtain ⟨d, hd⟩ : ∃ d : Tile S, p (c 0) ∈ d.target := ⟨_, Tile.mem_here _⟩
  rw [d.holAt_target hc hd, c.holAt_source hz, holAt_iff_analyticAt]
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (((d.symm.continuousAt hd).comp hc).comp (c.continuousAt hz))
  rw [← map_punct _ hz, eventually_map] at hp
  filter_upwards [hp, (c.open_source.eventually_mem hz).filter_mono nhdsWithin_le_nhds,
    ((hc.comp (c.continuousAt hz)).eventually
      (d.open_target.eventually_mem hd)).filter_mono nhdsWithin_le_nhds]
  exact fun _ h a b => (c.analytic d a h b).differentiableAt

lemma hol_cover (hp : Hol p) (hc : IsCoveringMap p) (γ : deck p) : Hol γ.val := by
  refine hol_cancel hp hc.isLocalHomeomorph γ.val.continuous ?_
  exact (show p ∘ γ.val = p from funext (deck_act γ)).symm ▸ hp

lemma deck_hol (hp : FiniteHol p) (γ : deck p) : Hol γ.val := by
  have h : Hol (p ∘ γ.val) := (show p ∘ γ.val = p from funext (deck_act γ)).symm ▸ hp.hol
  intro x
  refine removable γ.val.continuous.continuousAt ?_
  have t : Tendsto γ.val (𝓝[≠] x) (𝓝[≠] (γ.val x)) :=
    (γ.val.map_punctured_nhds_eq _).le
  filter_upwards [t.eventually (isolated (hp.hol _) (moving (hp.finite _)))] with y hy
  exact holAt_cancel γ.val.continuous.continuousAt (hp.hol _) hy.2 (h y)

lemma deck_finite [CompactSpace T] (hp : FiniteHol p) : Finite (deck p) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ T
  have get (i : ConnectedComponents T) :
      ∃ y : T, (y : ConnectedComponents T) = i ∧ p y ∉ branchValues p := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    obtain ⟨_, ⟨y, hy, rfl⟩, g⟩ := (dense hp.countable_branch).inter_open_nonempty
      _ (hp.isOpenMap _ isOpen_connectedComponent)
      (Nonempty.image p ⟨x, mem_connectedComponent⟩)
    exact ⟨y, ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hy).symm, g⟩
  choose y c r using get
  have (i : ConnectedComponents T) := (hp.finite (p (y i))).to_subtype
  refine Finite.of_injective
    (β := ∀ i, p ⁻¹' {p (y i)}) (fun γ i => ⟨γ.val (y i), deck_act γ _⟩) ?_
  intro γ δ h
  apply Subtype.ext
  ext x
  have eq : γ.val (y x) = δ.val (y x) := congrArg Subtype.val (congrFun h _)
  have sharp : Sharp p (γ.val (y x)) := by
    by_contra e; exact r x ⟨_, e, deck_act γ _⟩
  have near : γ.val =ᶠ[𝓝 (y x)] δ.val := by
    obtain ⟨u, hu, hj⟩ := sharp
    filter_upwards [γ.val.continuous.continuousAt hu,
      δ.val.continuous.continuousAt (eq ▸ hu)] with z a b
    exact hj a b ((deck_act γ z).trans (deck_act δ z).symm)
  have mem : y x ∈ connectedComponent x := by
    rw [← ConnectedComponents.coe_eq_coe.mp (c x)]
    exact mem_connectedComponent
  have pass := (continues (deck_hol hp γ) (deck_hol hp δ)).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem mem_connectedComponent
  exact (pass.mp near).self_of_nhds

omit [IsSurface U] in
lemma lift [SimplyConnectedSpace U] {f : U → S} (hp : Hol p) (hc : IsCoveringMap p)
    (hf : Hol f) {a : U} {t} (ht : p t = f a) :
    ∃ g, Hol g ∧ g a = t ∧ p ∘ g = f := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ U
  obtain ⟨g, ga, h⟩ := (hc.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ a t ht).exists
  exact ⟨g, hol_cancel hp hc.isLocalHomeomorph g.continuous (by rw [h]; exact hf), ga, h⟩

lemma lift_tile (hp : Hol p) (c : Tile S) (hc : IsCoveringMapOn p c.target)
    (hs : SimplyConnectedSpace c.source) {z t} (hz : z ∈ c.source) (ht : p t = c z) :
    ∃ d : Tile T, d.source = c.source ∧ d z = t ∧ EqOn (p ∘ d) c c.source := by
  have := c.open_source.locallyPathConnectedSpace
  obtain ⟨g, gz, h⟩ := (hc.existsUnique_continuousMap_lifts
    ⟨_, continuousOn_iff_continuous_domRestrict.mp c.continuousOn⟩
    (a₀ := ⟨z, hz⟩) ht (fun a => c.map_source a.prop)).exists
  let f := Function.extend Subtype.val g (fun _ => t)
  have e : c.source.domRestrict f = ⇑g :=
    funext (Subtype.val_injective.extend_apply g (fun _ => t))
  have cnt : ContinuousOn f c.source := by
    rw [continuousOn_iff_continuous_domRestrict, e]
    exact g.continuous
  have eq : EqOn (p ∘ f) c c.source := by
    rw [← e] at h
    exact fun w hw => congrFun h ⟨w, hw⟩
  have inj : InjOn f c.source := (c.injOn.congr eq.symm).of_comp
  have hol (w) (hw : w ∈ c.source) : HolAt f w := by
    have ht' : (p ∘ f) w ∈ c.target := (eq hw).symm ▸ c.map_source hw
    obtain ⟨d, hd, ed⟩ := hc.isLocalHomeomorphOn _ ht'
    exact holAt_cancel (cnt.continuousAt (c.open_source.mem_nhds hw)) (hp _)
      ⟨_, d.open_source.mem_nhds hd, ed ▸ d.injOn⟩
      ((c.hol hw).congr_of_eventuallyEq ((c.open_source.eventually_mem hw).mono (fun _ h => eq h)))
  exact ⟨Tile.ofInjOn _ _ c.open_source inj hol, rfl,
    (congrFun e ⟨z, hz⟩).trans gz, eq⟩

end FiniteSurfaceMaps

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
