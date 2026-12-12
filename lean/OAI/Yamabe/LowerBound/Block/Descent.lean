module

public import OAI.Yamabe.LowerBound.Block.AdaptedCharts
import OAI.Yamabe.LowerBound.Block.ChartStability
import OAI.Yamabe.MetricCollapse.Pullback
import OAI.Yamabe.MetricCollapse.LocalDecomposition
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure

/-!
Sum the cometric contributions over the finitely many sheets of the quotient meeting the
collar.
-/

namespace OAI

namespace Yamabe.LowerBound.Block

open Set Filter Topology Manifolds Surgery MetricCollapse BlockPoint
open Klein (width width_pos)
open scoped Yamabe.NormedInstances

variable {ρ d ε : ℝ} {φ : CornerCoordinates → blockManifold} {V : Submodule ℝ CornerCoordinates} {x : CornerCoordinates}

/-! ## Tube lemmas for sleeves -/

theorem thickenedCore_zero : thickenedCore 0 = core :=
  Set.ext fun _ => (by rw [thickenedCore, mem_ofPred_eq, neg_zero, depth_nonneg])

theorem compact_pants_thickenedCore (h : ε < width) :
    IsCompact {y : Pants | -ε ≤ Pants.boundary y} := by
  -- Contain it in the core together with the closed cuff segments.
  have hc (i) : IsCompact (Pants.cuff i '' (Icc (-ε) 0 ×ˢ univ)) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn fun _ hy =>
      (Pants.continuousAt_cuff i (abs_lt.mpr
        ⟨(neg_lt_neg h).trans_le hy.1.1, hy.1.2.trans_lt width_pos⟩)).continuousWithinAt
  refine (Pants.isCompact_core.union (isCompact_iUnion hc)).of_isClosed_subset
    (isClosed_le continuous_const Pants.continuous_boundary) ?_
  intro y hy
  rcases le_or_gt 0 (Pants.boundary y) with hy' | hy'
  · exact .inl ((Pants.core_boundary y).mpr hy')
  obtain ⟨i, hi⟩ := Pants.boundary_exists_band y (hy'.trans width_pos)
  right
  refine mem_iUnion.mpr ⟨i, _, ⟨?_, trivial⟩, Pants.cuff_inverseCollar i y hi⟩
  rw [Pants.inverseCollar_fst i y hi, ← Pants.boundary_band i y hi]
  exact ⟨hy, hy'.le⟩

theorem compact_thickenedCore (h : ε < width) : IsCompact (thickenedCore ε) := by
  let b := {y : Pants | -ε ≤ Pants.boundary y}
  have hs : thickenedCore ε = homeomorph ⁻¹' (univ ×ˢ (b ×ˢ b)) :=
    Set.ext fun _ => by
      rw [thickenedCore, mem_ofPred_eq, depth, le_min_iff]
      exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  have hc := compact_pants_thickenedCore h
  rw [hs, homeomorph.isCompact_preimage]
  exact isCompact_univ.prod (hc.prod hc)

section
variable {I : Type} [TopologicalSpace I] {o : I} {e : I → ℝ}
  {P : I → BlockPoint → Prop}

/-- Tube lemma with moving compactum. -/
theorem thickenedCore_tube (h : ε < width) (he : Tendsto e (𝓝 o) (𝓝 ε))
    (hP : ∀ z ∈ thickenedCore ε, ∀ᶠ p : I × BlockPoint in 𝓝 (o, z), P p.1 p.2) :
    ∀ᶠ i in 𝓝 o, ∀ z ∈ thickenedCore (e i), P i z := by
  obtain ⟨r, hr, hr'⟩ := exists_between h
  have ht : ∀ᶠ i in 𝓝 o, ∀ z ∈ thickenedCore r, z ∈ thickenedCore (e i) → P i z := by
    apply (compact_thickenedCore hr').eventually_forall_of_forall_eventually
    intro z _
    rcases le_or_gt (-ε) (depth z) with hz | hz
    · exact (hP z hz).mono fun _ hp _ => hp
    · -- Outside the limiting sleeve, so the condition becomes vacuous.
      filter_upwards [((continuous_depth.comp continuous_snd).tendsto (o, z)).eventually_lt
        (he.neg.comp continuousAt_fst) hz] with p hp
      intro hzp
      exact (hp.not_ge hzp).elim
  filter_upwards [ht, he.eventually (gt_mem_nhds hr)] with i hi hi'
  exact fun z hz => hi z ((neg_le_neg hi'.le).trans hz) hz

/-- To eventually get P at **all** lifts (in the moving sleeve),
it's enough to get it on one moving lift through each central lift. -/
theorem lift_tube {f : I → blockManifold} (h : ε < width)
    (hla : ∀ z ∈ thickenedCore ε, LocalDiffeomorphismAt ⊤ blockMap z)
    (he : Tendsto e (𝓝 o) (𝓝 ε)) (hf : ContinuousAt f o)
    (hP : ∀ z ∈ thickenedCore ε, blockMap z = f o →
      ∃ g, Tendsto g (𝓝 o) (𝓝 z) ∧
        blockMap ∘ g =ᶠ[𝓝 o] f ∧ ∀ᶠ i in 𝓝 o, P i (g i)) :
    ∀ᶠ i in 𝓝 o, ∀ z ∈ thickenedCore (e i), blockMap z = f i → P i z := by
  refine thickenedCore_tube h he fun z hz => ?_
  by_cases hz' : blockMap z = f o
  · obtain ⟨g, hg, heq, hP⟩ := hP z hz hz'
    obtain ⟨u, hu, hinj⟩ := (hla z hz).localHomeomorphismAt.exists_injOn
    filter_upwards [continuousAt_snd.preimage_mem_nhds hu,
      continuousAt_fst.preimage_mem_nhds (hg hu),
      continuousAt_fst.eventually heq, continuousAt_fst.eventually hP] with p hp hp' heq hP
    intro hmap
    exact hinj hp' hp (heq.trans hmap.symm) ▸ hP
  · have hleft : ContinuousAt (blockMap ∘ Prod.snd) (o, z) :=
      (hla z hz).continuousAt.comp continuousAt_snd
    filter_upwards [(hleft.ne_iff_eventually_ne (hf.comp continuousAt_fst)).mp hz'] with _ hne
    exact fun heq => (hne heq).elim

end

/-- Cleanness persists: change depth threshold and point a little, and
allow a small sleeve in place of the core. -/
public theorem HasAdaptedLifts.extend (h : HasAdaptedLifts ρ d φ V x) :
    ∀ᶠ t : ℝ × ℝ × CornerCoordinates in 𝓝 (0, d, x),
      HasAdaptedLifts ρ t.2.1 φ V t.2.2 (thickenedCore t.1) := by
  have hx : Tendsto (fun t : ℝ × ℝ × CornerCoordinates => t.2.2) (𝓝 (0, d, x)) (𝓝 x) :=
    continuousAt_snd.snd
  refine (Eventually.and (hx.eventually h.localDiffeomorphismAt.eventually) ?_).mono fun _ ht =>
    ⟨ht.1, ht.2⟩
  have hla : ∀ z ∈ thickenedCore 0, LocalDiffeomorphismAt ⊤ blockMap z := by
    rw [thickenedCore_zero]
    exact fun _ hz => localDiffeomorphismAt_blockMap hz
  refine lift_tube width_pos hla continuousAt_fst
    (h.localDiffeomorphismAt.continuousAt.comp hx) ?_
  rw [thickenedCore_zero]
  -- Just the original clean lift. Adaptedness persists along it.
  intro z hz hz'
  obtain ⟨p, hp, rfl, heq⟩ := h.lift z hz hz'
  refine ⟨_, hp.localDiffeomorphismAt.continuousAt.tendsto.comp hx, heq.comp_tendsto hx, ?_⟩
  filter_upwards [continuousAt_snd.eventually hp.eventually,
    hx.eventually heq.eventually_nhds] with _ hp' heq'
  exact ⟨p, hp', rfl, heq'⟩

/-! ## AdmissibleThickness sleeves -/

structure AdmissibleThickness (d ε : ℝ) : Prop where
  lt_width : ε < width
  core_subset : core ⊆ thickenedCore ε
  localDiffeomorphismAt_blockMap : ∀ z ∈ thickenedCore ε, LocalDiffeomorphismAt ⊤ blockMap z
  unique_lift : ∀ z ∈ thickenedCore ε, ∀ y, d ≤ depth y → blockMap z = blockMap y → z = y

/-- Once d > 0 is fixed, a sufficiently thin sleeve has no additional
lifts over the deep region. -/
theorem admissibleThickness_of_small (hd : 0 < d) : ∀ᶠ ε in 𝓝[>] 0, AdmissibleThickness d ε := by
  have hla : ∀ᶠ ε in 𝓝 0, ∀ z ∈ thickenedCore ε, LocalDiffeomorphismAt ⊤ blockMap z := by
    apply thickenedCore_tube width_pos tendsto_id
    rw [thickenedCore_zero]
    intro z hz
    exact continuousAt_snd.eventually (localDiffeomorphismAt_blockMap hz).eventually
  let deep := {y | d ≤ depth y}
  have hi : deep ⊆ interior core :=
    fun _ hy => depth_pos.mp (hd.trans_le hy)
  have hc : IsCompact deep :=
    isCompact_core.of_isClosed_subset (isClosed_le continuous_const continuous_depth)
      (hi.trans interior_subset)
  have hu : ∀ᶠ ε in 𝓝 0, ∀ y ∈ deep, ∀ z ∈ thickenedCore ε,
      blockMap z = blockMap y → z = y := by
    -- It suffices to allow y moving near a point of deep, where there
    -- is only one core lift and it's simply y itself.
    apply hc.eventually_forall_of_forall_eventually
    intro y hy
    have hby := localDiffeomorphismAt_blockMap (interior_subset (hi hy))
    refine lift_tube width_pos hla.self_of_nhds continuousAt_fst
      (hby.continuousAt.comp continuousAt_snd) ?_
    rw [thickenedCore_zero]
    intro z hz heq
    obtain rfl := (blockMap_interior (hi hy) hz).mp heq.symm
    exact ⟨Prod.snd, continuousAt_snd, .rfl, .of_forall fun _ => rfl⟩
  filter_upwards [hla.filter_mono nhdsWithin_le_nhds, hu.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds width_pos)]
    with ε hla hu he hthin
  refine ⟨hthin, ?_, hla, fun z hz y hy => hu y hy z hz⟩
  exact fun _ hz => (neg_nonpos.mpr (le_of_lt he)).trans (depth_nonneg.mpr hz)

/-!
## Trace and local computation

In a clean chart φ at x we want a germ computation. Index the fiber
over φ(x) in the sleeved blocks by i. It's finite by compactness
and local injectivity. Choose local lifts pᵢ of φ covering this
fiber; that's also the right list of lifts for nearby chart arguments,
except that some pᵢ may go outside the sleeve. Indeed:

* continuity prevents collisions;
* `lift_tube` prevents additional lifts appearing in the sleeve.

We can sum over i without restriction since any term outside the sleeve
contributes zero. Now pushing along blockMap and pulling along φ is just
pulling along pᵢ (chain rule). Thus the trace read in the chart is a
fixed finite sum of pulls along the local lifts. This is `descendedFamily_germ`;
it doesn't itself need to be adapted.
-/

/-- Send a raw cometric family to the quotient by summing over lifts. -/
public noncomputable def descendedFamily (s : FamilyField BlockPoint) :
    FamilyField blockManifold := by
  classical
  exact fun y => ∑ᶠ z, if blockMap z = y then (s z).push (diff blockMap z) else 0

variable {s : FamilyField BlockPoint}

theorem descendedFamily_blockInterior (hg : AdmissibleThickness d ε) (hd : 0 < d)
    (hs : BlockFamily ρ d s ε)
    {z : BlockPoint} (hz : d ≤ depth z) :
    (descendedFamily s).pull blockMap z = s z := by
  classical
  have hla := localDiffeomorphismAt_blockMap (depth_nonneg.mp (hd.le.trans hz))
  rw [FamilyField.pull_apply, descendedFamily, finsum_eq_single _ z]
  · rw [ite_eq_left rfl, CometricFamily.pull_push _ (isInvertible_differential hla)]
  · intro w hne
    split_ifs with hw
    · have hwo : w ∉ thickenedCore ε := fun h => hne (hg.unique_lift w h z hz hw)
      rw [hs.vanishes_off_thickenedCore w hwo, CometricFamily.push_zero]
    · rfl

theorem fiber_finite (hg : AdmissibleThickness d ε) (y : blockManifold) :
    (thickenedCore ε ∩ {z | blockMap z = y}).Finite := by
  apply (compact_thickenedCore hg.lt_width).induction_on (p := fun S => (S ∩ {z | blockMap z = y}).Finite)
  · rw [empty_inter]
    exact finite_empty
  · exact fun _ _ h h' => h'.subset (inter_subset_inter_left _ h)
  · intro _ _ h h'
    rw [union_inter_distrib_right]
    exact h.union h'
  · intro z hz
    obtain ⟨u, hu, hi⟩ := (hg.localDiffeomorphismAt_blockMap z hz).localHomeomorphismAt.exists_injOn
    exact ⟨u, nhdsWithin_le_nhds hu,
      Subsingleton.finite (fun _ h₁ _ h₂ => hi h₁.1 h₂.1 (h₁.2.trans h₂.2.symm))⟩

section
variable {I : Type} [Fintype I]

/-- Computation at a single point, given lifts covering the fiber in
the sleeve. Extra lifts outside the sleeve are OK. -/
theorem descendedFamily_at (hs : BlockFamily ρ d s ε)
    {p : I → CornerCoordinates → BlockPoint}
    (hp : ∀ i, blockMap ∘ p i =ᶠ[𝓝 x] φ ∧ LocalDiffeomorphismAt ⊤ (p i) x ∧ LocalDiffeomorphismAt ⊤ blockMap (p i x))
    (hj : Function.Injective (fun i => p i x))
    (hc : ∀ z ∈ thickenedCore ε, blockMap z = φ x → ∃ i, p i x = z) :
    (descendedFamily s).pull φ x = (∑ i, s.pull (p i)) x := by
  classical
  have htr :
      descendedFamily s (φ x) = ∑ i, (s (p i x)).push (diff blockMap (p i x)) := by
    unfold descendedFamily
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (fun i => p i x)),
      Finset.sum_image hj.injOn]
    · exact Finset.sum_congr rfl (fun i _ => ite_eq_left (hp i).1.self_of_nhds)
    · intro z hz
      rw [Function.mem_support] at hz
      split_ifs at hz with hm
      · have hy : z ∈ thickenedCore ε := by
          by_contra h
          rw [hs.vanishes_off_thickenedCore z h, CometricFamily.push_zero] at hz
          exact hz rfl
        obtain ⟨i, rfl⟩ := hc z hy hm
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · exact (hz rfl).elim
  rw [FamilyField.pull_apply, htr, Finset.sum_apply]
  -- Pull distributes, leaving one chain rule per summand.
  let L : CometricFamily (TangentFiber blockManifold) →+ CometricFamily CornerCoordinates :=
    ⟨⟨CometricFamily.pull (diff φ x), CometricFamily.pull_zero _⟩, fun _ _ => CometricFamily.pull_add ..⟩
  change L _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change CometricFamily.pull (diff φ x) _ = _
  obtain ⟨h, hp', hb⟩ := hp i
  rw [← diff_congr h, diff_comp (hb.smoothAt.of_le le_top) (hp'.smoothAt.of_le le_top),
    ← CometricFamily.pull_pull _ (isInvertible_differential hb), CometricFamily.pull_push _ (isInvertible_differential hb)]
  rfl

/-- The germ computation, given a cover by branches at the chart center. -/
theorem descendedFamily_germ (hg : AdmissibleThickness d ε) (hs : BlockFamily ρ d s ε)
    (hφ : ContinuousAt φ x)
    {p : I → CornerCoordinates → BlockPoint}
    (hp : ∀ i, blockMap ∘ p i =ᶠ[𝓝 x] φ ∧ LocalDiffeomorphismAt ⊤ (p i) x ∧ LocalDiffeomorphismAt ⊤ blockMap (p i x))
    (hj : Function.Injective (fun i => p i x))
    (hc : ∀ z ∈ thickenedCore ε, blockMap z = φ x → ∃ i, p i x = z) :
    (descendedFamily s).pull φ =ᶠ[𝓝 x] ∑ i, s.pull (p i) := by
  have hc' : ∀ᶠ w in 𝓝 x, ∀ z ∈ thickenedCore ε, blockMap z = φ w → ∃ i, p i w = z := by
    refine lift_tube hg.lt_width hg.localDiffeomorphismAt_blockMap tendsto_const_nhds hφ fun z hz hz' => ?_
    obtain ⟨i, rfl⟩ := hc z hz hz'
    exact ⟨p i, (hp i).2.1.continuousAt, (hp i).1, .of_forall fun _ => ⟨i, rfl⟩⟩
  have cont (i) := (hp i).2.1.continuousAt
  have hj' : ∀ᶠ w in 𝓝 x, Function.Injective (fun i => p i w) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    · exact (((cont i).ne_iff_eventually_ne (cont j)).mp (hj.ne h)).mono fun _ hne he =>
        (hne he).elim
  have hp' : ∀ᶠ w in 𝓝 x, ∀ i, blockMap ∘ p i =ᶠ[𝓝 w] φ ∧
      LocalDiffeomorphismAt ⊤ (p i) w ∧ LocalDiffeomorphismAt ⊤ blockMap (p i w) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨h, hp', hb⟩ := hp i
    exact h.eventually_nhds.and (hp'.eventually.and ((cont i).eventually hb.eventually))
  filter_upwards [hp', hj', hc'] with _ hp' hj' hc'
  exact descendedFamily_at hs hp' hj' hc'

end

/-! ## Tameness -/

theorem localDecomposition_sum {I : Type} [Fintype I]
    {q : I → FamilyField CornerCoordinates} {r : FamilyField CornerCoordinates} {hot : I → Prop} {P : Prop}
    (ht : ∀ i, LocalDecomposition V (q i) x (hot i))
    (hh : ∃ i, InitiallyPositive (q i x) ∧ (P → hot i))
    (he : r =ᶠ[𝓝 x] ∑ i, q i) :
    InitiallyPositive (r x) ∧ LocalDecomposition V r x P := by
  classical
  have ht' (s : Finset I) : LocalDecomposition V (∑ i ∈ s, q i) x False := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact LocalDecomposition.zero
    | @insert i _ h ih =>
        rw [Finset.sum_insert h]
        exact ((ht i).add ih).mono False.elim
  obtain ⟨i, hi, hh⟩ := hh
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he
  constructor
  · rw [he.self_of_nhds]
    exact hi.add_localDecomposition (ht' _)
  · exact ((ht i).add (ht' _)).transfer he (fun h => .inl (hh h))

theorem descendedFamily_localDecomposition (hg : AdmissibleThickness d ε) (hs : BlockFamily ρ d s ε)
    (h : HasAdaptedLifts ρ d φ V x (thickenedCore ε)) :
    InitiallyPositive (descendedFamily s (φ x)) ∧
      LocalDecomposition V ((descendedFamily s).pull φ) x (NearBoundary d (φ x)) := by
  -- Index branches by the fiber within the sleeve.
  let F := thickenedCore ε ∩ {z | blockMap z = φ x}
  let : Fintype F := (fiber_finite hg (φ x)).fintype
  choose p hp he hb using fun i : F => h.lift i i.property.1 i.property.2
  have htr : (descendedFamily s).pull φ =ᶠ[𝓝 x] ∑ i, s.pull (p i) := by
    refine descendedFamily_germ hg hs h.localDiffeomorphismAt.continuousAt (fun i => ⟨hb i, (hp i).localDiffeomorphismAt, ?_⟩) ?_ ?_
    · rw [he]
      exact hg.localDiffeomorphismAt_blockMap _ i.property.1
    · intro i j hij
      exact Subtype.ext ((he i).symm.trans (hij.trans (he j)))
    · exact fun z hz hz' => ⟨⟨z, hz, hz'⟩, he _⟩
  rw [← FamilyField.initiallyPositive_pull_iff h.localDiffeomorphismAt]
  refine localDecomposition_sum (fun i => hs.decomposition_on_chart (hp i)) ?_ htr
  -- At least one core lift; choose one of depth ≤ d if possible.
  obtain ⟨z, hz, hz', hw⟩ :
      ∃ z ∈ core, blockMap z = φ x ∧ (NearBoundary d (φ x) → depth z ≤ d) := by
    by_cases hsh : NearBoundary d (φ x)
    · obtain ⟨z, hz, hz', hw⟩ := hsh
      exact ⟨z, hz, hz', fun _ => hw⟩
    · obtain ⟨z, hz, hz'⟩ := blockMap_surjective (φ x)
      exact ⟨z, hz, hz', fun hw => (hsh hw).elim⟩
  let i : F := ⟨z, hg.core_subset hz, hz'⟩
  refine ⟨i, ?_⟩
  rw [FamilyField.initiallyPositive_pull_iff (hp i).localDiffeomorphismAt, he]
  exact ⟨hs.initiallyPositive z hz, fun hsh => ⟨hz, hw hsh⟩⟩

/-- For sufficiently small thickness the contributions on the sheets descend to a regular
family, which agrees with the pants product deep inside the block. -/
public theorem descendedFamily_spec (hd : 0 < d) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ s}, BlockFamily ρ d s ε →
      (∀ z, d ≤ depth z → (descendedFamily s).pull blockMap z = s z) ∧
      ∀ {φ V x}, HasAdaptedLifts ρ d φ V x (thickenedCore ε) →
        InitiallyPositive (descendedFamily s (φ x)) ∧ LocalDecomposition V ((descendedFamily s).pull φ) x (NearBoundary d (φ x)) := by
  filter_upwards [admissibleThickness_of_small hd] with _ hg
  exact fun {_ _} hs => ⟨fun _ => descendedFamily_blockInterior hg hd hs, fun {_ _ _} => descendedFamily_localDecomposition hg hs⟩

end Yamabe.LowerBound.Block

end OAI
