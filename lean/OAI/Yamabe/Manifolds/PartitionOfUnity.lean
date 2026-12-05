module

public import OAI.Yamabe.Manifolds.SmoothBumps
public import OAI.Yamabe.Manifolds.Smooth.Operations
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace OAI

/-!
# HasSmoothBumps spaces and smooth partitions of unity

A space is `HasSmoothBumps n` if it admits arbitrarily small point cutoffs.
Here we prove basic consequences in a Lindelöf space:
* `partitionOfUnity`: partition of unity subordinate to a cover
* `cutoff`: cutoff equal to one near a specified closed set

As usual the Lindelöf assumption can be weakened, e.g. disjoint union of
Lindelöf spaces, but we won't need this.
-/

public section
open Filter Set Topology

namespace Yamabe.Manifolds

variable {X : Type*} [TopologicalSpace X] [Space X]

section Pou
variable [LindelofSpace X] {ι : Type*}

omit [Space X] in
lemma exists_cover_nat [Nonempty X] (U : X → Set X) (h : ∀ x, U x ∈ 𝓝 x) :
    ∃ a : ℕ → X, ∀ x, ∃ j, U (a j) ∈ 𝓝 x := by
  obtain ⟨t, ht, -, hcov⟩ := isLindelof_univ.elim_nhds_subcover (fun x => interior (U x))
    (fun x _ => interior_mem_nhds.mpr (h x))
  replace hcov : ∀ x, ∃ z ∈ t, U z ∈ 𝓝 x := by
    simpa only [subset_def, mem_univ, forall_const, mem_iUnion, exists_prop,
      mem_interior_iff_mem_nhds] using hcov
  obtain ⟨z, hz, -⟩ := hcov (Classical.ofNonempty)
  obtain ⟨a, rfl⟩ := ht.exists_eq_range ⟨z, hz⟩
  refine ⟨a, fun x => ?_⟩
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hcov x
  exact ⟨j, hj⟩

/-- Smooth partition of unity subordinate to a given cover. -/
lemma partitionOfUnity (n : ℕ∞) [HasSmoothBumps n X] (U : ι → Set X) (h : ∀ x, ∃ i, U i ∈ 𝓝 x) :
    ∃ p : PartitionOfUnity ι X, (∀ i, Smooth n (p i)) ∧ ∀ i, tsupport (p i) ⊆ U i := by
  classical
  cases isEmpty_or_nonempty X
  · exact ⟨⟨0, isEmptyElim, le_rfl, isEmptyElim, isEmptyElim⟩, fun _ => isEmptyElim,
      fun _ _ => isEmptyElim ‹X›⟩
  obtain ⟨b, c, hb, hc, hbc, hcov⟩ :
      ∃ (b : ℕ → X → ℝ) (c : ℕ → ι),
        (∀ j, Smooth n (b j)) ∧ (∀ j, tsupport (b j) ⊆ U (c j)) ∧
        (∀ j x, b j x ∈ Icc 0 1) ∧ ∀ x, ∃ j, {y | b j y = 1} ∈ 𝓝 x := by
    choose i hi using h
    choose f hf hs he hf01 using fun x => HasSmoothBumps.bump (n := n) (hi x)
    obtain ⟨a, ha⟩ := exists_cover_nat (fun x => {y | f x y = 1}) he
    exact ⟨f ∘ a, i ∘ a, fun _ => hf _, fun _ => hs _, fun _ => hf01 _, ha⟩
  -- Gain over bump j and residual after preceding bumps.
  let r (j : ℕ) (x : X) := ∏ k ∈ Finset.range j, (1 - b k x)
  let w (j : ℕ) (x : X) := r j x * b j x
  let p (i : ι) (x : X) := ∑ᶠ j, if c j = i then w j x else 0
  have hr {x : X} {l j : ℕ} (hl : b l x = 1) (hj : l < j) : r j x = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp only [hl, sub_self])
  have hp {x : X} {l : ℕ} (hl : b l x = 1) (i : ι) :
      p i x = ∑ j ∈ (Finset.range (l + 1)).filter (fun j => c j = i), w j x := by
    rw [Finset.sum_filter]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    contrapose! hj
    have : l < j := Nat.lt_of_succ_le (le_of_not_gt fun h => hj (Finset.mem_range.mpr h))
    simp [Function.mem_support, w, hr hl this]
  have hw (j : ℕ) : Smooth n (w j) :=
    (Smooth.prod (fun k _ => smooth_const.sub (hb k))).mul (hb j)
  have sm (i : ι) : Smooth n (p i) := by
    intro x
    obtain ⟨l, hl⟩ := hcov x
    exact (Smooth.sum (fun j _ => hw j) x).congr_of_eventuallyEq <|
      mem_of_superset hl fun y hy => hp hy i
  have hsup {x : X} {l : ℕ} (hl : b l x = 1) :
      Function.support (fun i => p i x) ⊆ (Finset.range (l + 1)).image c := by
    intro i hi
    by_contra h
    apply hi
    change p i x = 0
    rw [hp hl]
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hj, hc⟩ := Finset.mem_filter.mp hj
    exact (h (Finset.mem_image.mpr ⟨j, hj, hc⟩)).elim
  have hsum (x : X) : ∑ᶠ i, p i x = 1 := by
    obtain ⟨l, hl⟩ := hcov x
    replace hl : b l x = 1 := (show x ∈ {y | b l y = 1} from mem_of_mem_nhds hl)
    have telescopes (j : ℕ) : ∑ k ∈ Finset.range j, w k x = 1 - r j x := by
      induction j with
      | zero => simp [r]
      | succ j ih =>
        rw [Finset.sum_range_succ, ih,
          show r (j + 1) x = r j x * (1 - b j x) from Finset.prod_range_succ _ _]
        dsimp only [w]
        ring
    rw [finsum_eq_sum_of_support_subset _ (hsup hl)]
    simp_rw [hp hl]
    rw [Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem c hj),
      telescopes, hr hl (lt_add_one l), sub_zero]
  refine ⟨⟨fun i => ⟨p i, (sm i).continuous⟩, ?_, ?_,
    fun x _ => hsum x, fun x => (hsum x).le⟩, sm, ?_⟩
  · intro x
    obtain ⟨l, hl⟩ := hcov x
    exact ⟨_, hl, (Finset.finite_toSet ((Finset.range (l + 1)).image c)).subset
      (fun i ⟨_, hi, hy⟩ => hsup hy hi)⟩
  · intro i x
    change 0 ≤ p i x
    obtain ⟨l, hl⟩ := hcov x
    rw [hp (show b l x = 1 from (show x ∈ {y | b l y = 1} from mem_of_mem_nhds hl))]
    exact Finset.sum_nonneg fun j _ => mul_nonneg
      (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (hbc k x).2)
      (hbc j x).1
  · intro i x hx
    contrapose! hx
    rw [notMem_tsupport_iff_eventuallyEq]
    obtain ⟨l, hl⟩ := hcov x
    have hz : ∀ᶠ y in 𝓝 x, ∀ j ∈ (Finset.range (l + 1)).filter (fun j => c j = i), b j y = 0 := by
      rw [Finset.eventually_all]
      intro j hj
      apply notMem_tsupport_iff_eventuallyEq.mp
      exact fun hm => hx ((Finset.mem_filter.mp hj).2 ▸ hc j hm)
    filter_upwards [hl, hz] with y hy hz'
    change p i y = 0
    rw [hp hy]
    exact Finset.sum_eq_zero fun j hj => by simp only [w, hz' j hj, mul_zero]

lemma cutoff (n : ℕ∞) [HasSmoothBumps n X] {k s : Set X} (hk : IsClosed k)
    (hs : ∀ x ∈ k, s ∈ 𝓝 x) :
    ∃ f : X → ℝ, Smooth n f ∧ tsupport f ⊆ s ∧ (∀ x ∈ k, f =ᶠ[𝓝 x] fun _ => 1) ∧
      ∀ x, f x ∈ Icc 0 1 := by
  let V (i : Bool) := if i then s else kᶜ
  have h (x : X) : ∃ i, V i ∈ 𝓝 x := by
    by_cases hx : x ∈ k
    · exact ⟨true, hs x hx⟩
    · exact ⟨false, hk.isOpen_compl.mem_nhds hx⟩
  obtain ⟨p, hp, hsupp⟩ := partitionOfUnity n V h
  refine ⟨p true, hp _, hsupp true, ?_, fun x => ⟨p.nonneg _ _, p.le_one _ _⟩⟩
  intro x hx
  have : p false =ᶠ[𝓝 x] (0 : X → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hm => hsupp false hm hx)
  filter_upwards [this] with y hy
  change p false y = 0 at hy
  simpa [finsum_eq_sum_of_fintype, hy] using p.sum_eq_one (mem_univ y)

end Pou

lemma cutoff_compact (n : ℕ∞) [HasSmoothBumps n X] {k s : Set X} (hk : IsCompact k)
    (hs : ∀ x ∈ k, s ∈ 𝓝 x) :
    ∃ f : X → ℝ, Smooth n f ∧ tsupport f ⊆ s ∧ (∀ x ∈ k, f =ᶠ[𝓝 x] fun _ => 1) ∧
      ∀ x, f x ∈ Icc 0 1 := by
  choose b hb hsupp he hb01 using fun i : k => HasSmoothBumps.bump (n := n) (hs i i.property)
  obtain ⟨t, ht⟩ := hk.elim_nhds_subcover'
    (fun x h => interior {y | b ⟨x, h⟩ y = 1})
    (fun x h => interior_mem_nhds.mpr (he ⟨x, h⟩))
  refine ⟨fun x => 1 - ∏ i ∈ t, (1 - b i x),
    smooth_const.sub (Smooth.prod (fun i _ => smooth_const.sub (hb i))), ?_, ?_, ?_⟩
  · intro x
    contrapose
    intro hx
    rw [notMem_tsupport_iff_eventuallyEq]
    have hz : ∀ᶠ y in 𝓝 x, ∀ i ∈ t, 1 - b i y = 1 := by
      rw [Finset.eventually_all]
      exact fun i _ => (notMem_tsupport_iff_eventuallyEq.mp
        (fun hm => hx (hsupp i hm))).mono fun y h => by rw [h, Pi.zero_apply, sub_zero]
    exact hz.mono fun y h => by simp only [Finset.prod_eq_one h, sub_self, Pi.zero_apply]
  · intro x hx
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (ht hx)
    filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
    change b i y = 1 at hy
    rw [Finset.prod_eq_zero hi (by rw [hy, sub_self]), sub_zero]
  · intro x
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀
      (fun i _ => sub_nonneg.mpr (hb01 i x).2)
      (fun i _ => sub_le_self _ (hb01 i x).1)),
      sub_le_self _ (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hb01 i x).2))⟩

variable {n : ℕ∞} {Y : Type*} [TopologicalSpace Y] [Space Y]

lemma HasSmoothBumps.of_le [HasSmoothBumps n X] {m : ℕ∞} (hm : m ≤ n) : HasSmoothBumps m X := by
  constructor
  intro x s hs
  obtain ⟨f, hf, h⟩ := HasSmoothBumps.bump (n := n) hs
  exact ⟨f, hf.of_le hm, h⟩

lemma HasSmoothBumps.inducing {e : X → Y} (he : Smooth n e) (hi : IsInducing e) [HasSmoothBumps n Y] :
    HasSmoothBumps n X := by
  constructor
  intro x s hs
  rw [hi.nhds_eq_comap] at hs
  obtain ⟨t, ht, hs⟩ := hs
  obtain ⟨f, hf, hft, hfx, hf01⟩ := HasSmoothBumps.bump (n := n) ht
  refine ⟨_, hf.comp he, (tsupport_comp_subset_preimage _ he.continuous).trans ?_,
    he.continuous.continuousAt.eventually hfx, fun _ => hf01 _⟩
  exact (preimage_mono hft).trans hs

instance (priority := 10) HasSmoothBumps.subtype [HasSmoothBumps n X] {p : X → Prop} :
    HasSmoothBumps n (Subtype p) :=
  HasSmoothBumps.inducing smooth_subtype_val IsInducing.subtypeVal

instance HasSmoothBumps.prod [HasSmoothBumps n X] [HasSmoothBumps n Y] : HasSmoothBumps n
    (X × Y) where
  bump := by
    rintro ⟨x, y⟩ s hs
    obtain ⟨u, hu, v, hv, hs⟩ := mem_nhds_prod_iff.mp hs
    obtain ⟨f, hf, hfu, hfx, hf01⟩ := HasSmoothBumps.bump (n := n) hu
    obtain ⟨g, hg, hgv, hgy, hg01⟩ := HasSmoothBumps.bump (n := n) hv
    refine ⟨_, (hf.comp smooth_fst).mul (hg.comp smooth_snd), ?_, ?_, fun z => ?_⟩
    · intro z hz
      apply hs
      exact ⟨hfu (tsupport_comp_subset_preimage _ continuous_fst (tsupport_mul_subset_left hz)),
        hgv (tsupport_comp_subset_preimage _ continuous_snd (tsupport_mul_subset_right hz))⟩
    · filter_upwards [continuous_fst.continuousAt.eventually hfx,
        continuous_snd.continuousAt.eventually hgy] with z hx hy
      exact (congrArg₂ (· * ·) hx hy).trans (one_mul _)
    · exact ⟨mul_nonneg (hf01 _).1 (hg01 _).1,
        (mul_le_of_le_one_left (hg01 _).1 (hf01 _).2).trans (hg01 _).2⟩

instance (priority := 100) HasSmoothBumps.normed {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] : HasSmoothBumps n E where
  bump := by
    intro x s hs
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
    let f : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    exact ⟨f, smooth_iff.mpr f.contDiff, by rw [f.tsupport_eq]; exact h,
      f.eventuallyEq_one, fun _ => ⟨f.nonneg, f.le_one⟩⟩

end Yamabe.Manifolds

end

end OAI
