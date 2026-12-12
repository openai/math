module
public import Mathlib.Topology.PartitionOfUnity
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth bumps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Filter Topology
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [Plots X]

/-- Smooth bump in a chart. -/
lemma RegChart.exists_bump [T2Space X] {k : Reg}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E]
    (e : RegChart k X E) {x : X} (hx : x ∈ e.source) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ f : X → ℝ, (∀ y, SmoothAt f y) ∧ tsupport f ⊆ s ∧ HasCompactSupport f ∧
      (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧ f =ᶠ[𝓝 x] 1 := by
  have h : (e.target ∩ e.symm ⁻¹' s) ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let φ : ContDiffBump (e x) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hφ : tsupport φ ⊆ e.target ∩ e.symm ⁻¹' s := φ.tsupport_eq ▸ sub
  let K := e.symm '' tsupport φ
  have Ksub : K ⊆ s := image_subset_iff.mpr (fun _ hy => (hφ hy).2)
  have Ksource : K ⊆ e.source :=
    image_subset_iff.mpr (fun _ hy => e.map_target (hφ hy).1)
  have cpt : IsCompact K :=
    φ.hasCompactSupport.image_of_continuousOn
      (fun _ hy => (e.symm.continuousAt (hφ hy).1).continuousWithinAt)
  let f := e.source.indicator (φ ∘ e)
  have supp : Function.support f ⊆ K := by
    intro y hy
    unfold f at hy
    rw [support_indicator] at hy
    exact ⟨_, subset_closure hy.2, e.left_inv hy.1⟩
  have tsupp : tsupport f ⊆ K := closure_minimal supp cpt.isClosed
  have eq (y) (hy : y ∈ e.source) : φ ∘ e =ᶠ[𝓝 y] f :=
    (e.open_source.eventually_mem hy).mono fun _ hz => (indicator_of_mem hz _).symm
  refine ⟨f, ?_, tsupp.trans Ksub, cpt.of_isClosed_subset (isClosed_tsupport _) tsupp, ?_,
    (eq x hx).symm.trans ((e.continuousAt hx).tendsto.eventually φ.eventuallyEq_one)⟩
  · intro y
    by_cases hy : y ∈ K
    · exact ((smoothAt_of_contDiff φ.contDiff).comp (e.smoothAt (Ksource hy))).congr (eq y (Ksource hy))
    · exact regAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp (mt (@tsupp y) hy)).symm
  · intro y; unfold f
    by_cases hy : y ∈ e.source
    · rw [indicator_of_mem hy]
      exact ⟨φ.nonneg, φ.le_one⟩
    · rw [indicator_of_notMem hy]
      exact ⟨le_rfl, zero_le_one⟩

class HasBump (X : Type*) [TopologicalSpace X] [Plots X] : Prop where
  exists_bump {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ f : X → ℝ, (∀ y, SmoothAt f y) ∧ tsupport f ⊆ s ∧ HasCompactSupport f ∧
      (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧ f =ᶠ[𝓝 x] 1

export HasBump (exists_bump)

instance (priority := 100) [CManifold X] [T2Space X] : HasBump X where
  exists_bump {x} _ hs := by
    obtain ⟨e, hx⟩ := hasDim_cdim x
    exact e.exists_bump hx hs

instance (priority := 100) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Plots E] [IsSmoothModel E] : HasBump E where
  exists_bump hs := (RegChart.refl .smooth E).exists_bump (mem_univ _) hs

lemma HasBump.locallyCompactSpace (X : Type*) [TopologicalSpace X] [Plots X] [HasBump X] :
    LocallyCompactSpace X where
  local_compact_nhds x s hs := by
    obtain ⟨f, _, sub, cpt, _, eq⟩ := exists_bump hs
    exact ⟨tsupport f, eq.mono (fun y hy => subset_closure (show f y ≠ 0 by rw [hy]; exact one_ne_zero)),
      sub, cpt⟩

open Function in
private lemma combine_bumps {ι : Type*} (f : ι → X → ℝ)
    (sm : ∀ i x, SmoothAt (f i) x) (rg : ∀ i x, f i x ∈ Icc (0 : ℝ) 1)
    (lf : LocallyFinite (fun i => support (f i)))
    {s : Set X} (cov : ∀ x ∈ s, ∃ i, f i =ᶠ[𝓝 x] 1) :
    ∃ g : X → ℝ, (∀ x, SmoothAt g x) ∧ tsupport g ⊆ ⋃ i, tsupport (f i) ∧
      (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ g =ᶠ[𝓝ˢ s] 1 := by
  let g (x) := 1 - ∏ᶠ i, (1 - f i x)
  have geq (x) (I : Finset ι) (hI : support (fun i => f i x) ⊆ ↑I) :
      g x = 1 - ∏ i ∈ I, (1 - f i x) :=
    congrArg (1 - ·) (finprod_eq_prod_of_mulSupport_subset _
      (by simpa only [mulSupport, ne_eq, sub_eq_self, support] using hI))
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨I, hI⟩ := lf.exists_finset_support x
    have : SmoothAt (fun y => 1 - ∏ i ∈ I, (1 - f i y)) x :=
      regAt_const.sub (RegAt.prod (fun i _ => regAt_const.sub (sm i x)))
    exact this.congr (hI.mono fun y h => (geq y I h).symm)
  · refine closure_minimal ?_ (lf.closure.isClosed_iUnion (fun i => isClosed_closure))
    intro x hx
    by_contra hn
    have : support (fun i => f i x) ⊆ ↑(∅ : Finset ι) :=
      fun i hi => (hn (mem_iUnion.mpr ⟨i, subset_closure hi⟩)).elim
    exact hx (by rw [geq _ _ this, Finset.prod_empty, sub_self])
  · intro x
    obtain ⟨I, hI⟩ := lf.exists_finset_support x
    rw [geq x I hI.self_of_nhds]
    have nn : ∀ i ∈ I, 0 ≤ 1 - f i x := fun i _ => sub_nonneg.mpr (rg i x).2
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ nn (fun i _ => sub_le_self _ (rg i x).1)),
      sub_le_self _ (Finset.prod_nonneg nn)⟩
  · apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    obtain ⟨i, hi⟩ := cov x hx
    obtain ⟨I, hI⟩ := lf.exists_finset_support x
    filter_upwards [hI, hi] with y hy ey
    change f i y = 1 at ey
    have h : i ∈ I := hy (show f i y ≠ 0 by rw [ey]; exact one_ne_zero)
    rw [geq y I hy, Finset.prod_eq_zero h (by rw [ey, sub_self]), sub_zero]; rfl

variable [HasBump X] {s t : Set X}

lemma exists_bump_compact (hs : IsCompact s) (ht : t ∈ 𝓝ˢ s) :
    ∃ f : X → ℝ, (∀ x, SmoothAt f x) ∧ tsupport f ⊆ t ∧ HasCompactSupport f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ f =ᶠ[𝓝ˢ s] 1 := by
  choose f sm sub cpt rg eq using fun x : s =>
    exists_bump (mem_nhdsSet_iff_forall.mp ht x x.2)
  let U (x : s) := {y | f x =ᶠ[𝓝 y] 1}
  obtain ⟨I, hI⟩ := hs.elim_finite_subcover U
    (fun _ => isOpen_iff_mem_nhds.mpr (fun _ h => eventually_eventually_nhds.mpr h))
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, eq ⟨x, hx⟩⟩)
  obtain ⟨g, smg, subg, rgg, eqg⟩ := combine_bumps (fun i : I => f i)
    (fun i => sm i) (fun i => rg i) (locallyFinite_of_finite _)
    (s := s) (by
      intro x hx
      obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (hI hx)
      exact ⟨⟨i, hi⟩, hx'⟩)
  exact ⟨g, smg, subg.trans (iUnion_subset (fun i => sub i)),
    (isCompact_iUnion (fun i : I => cpt i)).of_isClosed_subset (isClosed_tsupport _) subg,
    rgg, eqg⟩

variable [ParacompactSpace X] [NormalSpace X]

lemma exists_bump_closed (hs : IsClosed s) (ht : t ∈ 𝓝ˢ s) :
    ∃ g : X → ℝ, (∀ x, SmoothAt g x) ∧ tsupport g ⊆ t ∧
      (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ g =ᶠ[𝓝ˢ s] 1 := by
  have := HasBump.locallyCompactSpace X
  choose K hK sub cpt using fun x : s => LocallyCompactSpace.local_compact_nhds (x : X) t
    (mem_nhdsSet_iff_forall.mp ht x x.2)
  obtain ⟨U, op, cov, lf, subU⟩ := precise_refinement_set hs (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hK ⟨x, hx⟩)⟩)
  have usub x : U x ⊆ K x := (subU x).trans interior_subset
  obtain ⟨V, covV, cl, subV⟩ := exists_subset_iUnion_closed_subset hs op
    (fun x _ => lf.point_finite x) cov
  choose f sm subf _ rg eq using fun x => exists_bump_compact
    ((cpt x).of_isClosed_subset (cl x) ((subV x).trans (usub x)))
    ((op x).mem_nhdsSet.mpr (subV x))
  obtain ⟨g, smg, subg, rgg, eqg⟩ := combine_bumps f sm rg
    (lf.subset (fun x => subset_closure.trans (subf x)))
    (s := s) (by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (covV hx)
      exact ⟨i, eventually_nhdsSet_iff_forall.mp (eq i) _ hi⟩)
  exact ⟨g, smg, subg.trans (iUnion_subset fun i => ((subf i).trans (usub i)).trans (sub i)),
    rgg, eqg⟩

lemma exists_partition {ι : Type*} (hs : IsClosed s) (U : ι → Set X)
    (op : ∀ i, IsOpen (U i)) (cov : s ⊆ ⋃ i, U i) :
    ∃ f : PartitionOfUnity ι X s, (∀ i x, SmoothAt (f i) x) ∧ f.IsSubordinate U := by
  classical
  refine (BumpCovering.exists_isSubordinate_of_prop
    (fun g => ∀ x, SmoothAt g x) ?_ hs U op cov).elim ?done
  case done =>
    rintro f ⟨sm, sub⟩
    refine ⟨f.toPartitionOfUnity, fun i x => ?_, sub.toPartitionOfUnity⟩
    obtain ⟨I, hI⟩ := f.locallyFinite.exists_finset_support x
    have h : SmoothAt (fun y => f i y * ∏ j ∈ I with WellOrderingRel j i, (1 - f j y)) x :=
      (sm i x).mul (RegAt.prod (fun j _ => regAt_const.sub (sm j x)))
    exact h.congr (hI.mono fun y hy =>
      (f.toPartitionOfUnity_eq_mul_prod i y I (fun _ _ h => hy h)).symm)
  · intro a b ha hb d
    obtain ⟨g, sm, sub, rg, eq⟩ := exists_bump_closed hb
      (ha.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp d.symm))
    exact ⟨⟨g, continuous_iff_continuousAt.mpr (fun x => (sm x).continuousAt)⟩, sm,
      fun _ hx => by_contra (fun h => sub (subset_closure h) hx),
      fun x hx => (eventually_nhdsSet_iff_forall.mp eq x hx).self_of_nhds, rg⟩

end OAI.NumberTheory.Transcendence.Analytic
