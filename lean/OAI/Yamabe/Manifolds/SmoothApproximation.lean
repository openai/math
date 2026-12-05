module
public import OAI.Yamabe.Manifolds.ConvexConstraints
public import OAI.Yamabe.Manifolds.ChartCalculus
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.PartitionOfUnity

namespace OAI

/-!
# Smooth approximation

For a continuous map from a fine Lindelöf space into a boundaryless manifold, already
smooth near a closed set, we can make a smooth approximation agreeing there
(and staying in any prescribed open neighborhood of the graph).

Proof by countably many local modifications. At each step we work in one chart and make a
smooth vector-valued approximation, fading out using a bump function. A fixed open graph
constraint makes sure necessary charts keep working throughout the construction.
-/

open Set Filter Topology

namespace Yamabe.Manifolds

variable {X Y E : Type*} [TopologicalSpace X] [Space X]
  [TopologicalSpace Y] [Space Y] [Model Y E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable (n : ℕ∞) [HasSmoothBumps n X] [LindelofSpace X] {f : X → Y} {k : Set X} {t : Set (X × Y)}

/-- Smooth bump covering subordinate to an open cover of a closed set. -/
public theorem smooth_bump_cover {ι : Type*} (hk : IsClosed k) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : k ⊆ ⋃ i, U i) :
    ∃ b : BumpCovering ι X k, (∀ i, Smooth n (b i)) ∧ b.IsSubordinate U := by
  have : RegularSpace X := by
    refine .of_exists_mem_nhds_isClosed_subset fun x s hs => ?_
    obtain ⟨b, -, hb, he, -⟩ := HasSmoothBumps.bump (n := n) hs
    refine ⟨_, ?_, isClosed_tsupport _, hb⟩
    filter_upwards [he] with y hy
    exact subset_closure (show b y ≠ 0 by rw [hy]; exact one_ne_zero)
  have : ParacompactSpace X := by
    constructor
    intro α s hs hc
    obtain ⟨p, -, hp⟩ := partitionOfUnity n s fun x => by
      obtain ⟨a, hx⟩ := mem_iUnion.mp (hc.symm ▸ mem_univ x)
      exact ⟨a, (hs a).mem_nhds hx⟩
    refine ⟨α, fun a => Function.support (p a), fun a => (p a).continuous.isOpen_support,
      ?_, p.locallyFinite, fun a => ⟨a, subset_closure.trans (hp a)⟩⟩
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, h⟩ := p.exists_pos (mem_univ x)
    exact mem_iUnion.mpr ⟨a, h.ne'⟩
  refine BumpCovering.exists_isSubordinate_of_prop (Smooth n) ?_ hk U ho hc
  intro s t hs ht hd
  obtain ⟨g, hg, hg₀, hg₁, hm⟩ := cutoff n (s := sᶜ) ht
    fun x hx => hs.isOpen_compl.mem_nhds (fun h => Set.disjoint_left.mp hd h hx)
  refine ⟨⟨g, hg.continuous⟩, hg, fun x hx => ?_, fun x hx => (hg₁ x hx).self_of_nhds, hm⟩
  exact image_eq_zero_of_notMem_tsupport (fun h => hg₀ h hx)

/-- Region allowing smooth change to coordinates and back. -/
private def patch (c : Y) : Set Y :=
  interior {y | SmoothAt n (coord c) y ∧ inverseCoord c (coord c y) = y ∧ SmoothAt n (inverseCoord c) (coord c y)}

private theorem center_mem_patch [Unparameterized Y] [RegularModel Y n] [Boundaryless Y]
    (c : Y) : c ∈ patch n c := by
  have := reg_zero Y n
  have hSA : SmoothAt n (coord c) c := smoothAt_coord_self _
  have hSA' : SmoothAt n (inverseCoord c) (coord c c) :=
    (smoothOn_inverseCoord c).smoothAt (Boundaryless.inside c)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hSA.eventually, chartSource_mem c,
    hSA.continuousAt.eventually hSA'.eventually] with y hy hy' hy''
  exact ⟨hy, inverseCoord_coord_plain hy', hy''⟩

/-- One modification in a chart where the bump is supported.
Preserve smoothness and additionally produce smoothness on the bump's plateau. -/
private theorem modify (ht : IsOpen t) (c : Y) (b : X → ℝ)
    (hb : Smooth n b) (hb₁ : ∀ x, b x ∈ Icc 0 1)
    (hf : Continuous f) (hft : ∀ x, (x, f x) ∈ t)
    (hc : MapsTo f (tsupport b) (patch n c)) :
    ∃ g, (Continuous g ∧ ∀ x, (x, g x) ∈ t) ∧
      (∀ x ∉ tsupport b, g =ᶠ[𝓝 x] f) ∧
      ∀ x, SmoothAt n f x ∨ b =ᶠ[𝓝 x] 1 → SmoothAt n g x := by
  classical
  -- Approximate the coordinate function
  let v : X → E := coord c ∘ f
  have hv x (hx : x ∈ tsupport b) : ContinuousAt v x :=
    (interior_subset (hc hx)).1.continuousAt.comp hf.continuousAt
  let w := {p : X × E | SmoothAt n (inverseCoord c) p.2 ∧ (p.1, inverseCoord c p.2) ∈ t}
  have hw : IsOpen w := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => inter_mem ?_ ?_
    · exact continuousAt_snd.eventually hp.1.eventually
    · exact (continuousAt_fst.prodMk (hp.1.continuousAt.comp continuousAt_snd))
        (ht.mem_nhds hp.2)
  have hvw x (hx : x ∈ tsupport b) : (x, v x) ∈ w := by
    obtain ⟨-, e, hi⟩ := interior_subset (hc hx)
    exact ⟨hi, e.symm ▸ hft x⟩
  obtain ⟨a, ha, haw⟩ := approx_smooth_vector n (isClosed_tsupport b)
    (fun x hx => (hv x hx).continuousWithinAt) (fun x hx => hw.mem_nhds (hvw x hx))
  -- Blend and patch back
  let d (x : X) := (1 - b x) • v x + b x • a x
  have hd x (hx : x ∈ tsupport b) : (x, d x) ∈ w :=
    haw x hx _ ⟨_, _, sub_nonneg.mpr (hb₁ x).2, (hb₁ x).1, sub_add_cancel _ _, rfl⟩
  have hsai x (hx : x ∈ tsupport b) : SmoothAt n (inverseCoord c) (d x) := (hd x hx).1
  let g (x : X) := if x ∈ tsupport b then inverseCoord c (d x) else f x
  have hg x (hx : x ∈ tsupport b) : g =ᶠ[𝓝 x] inverseCoord c ∘ d := by
    filter_upwards [hf.continuousAt.eventually (isOpen_interior.mem_nhds (hc hx))] with y hy
    by_cases h : y ∈ tsupport b
    · exact ite_eq_left h
    · simpa only [g, ite_eq_right h, v, Function.comp_apply, d, image_eq_zero_of_notMem_tsupport h,
        sub_zero, one_smul, zero_smul, add_zero] using (interior_subset hy).2.1.symm
  have hgf x (hx : x ∉ tsupport b) : g =ᶠ[𝓝 x] f := by
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hx] with y hy
    exact ite_eq_right hy
  refine ⟨g, ⟨continuous_iff_continuousAt.mpr fun x => ?_, fun x => ?_⟩, hgf, ?_⟩
  · by_cases hx : x ∈ tsupport b
    · have hdc : ContinuousAt d x :=
        ((continuousAt_const.sub hb.continuous.continuousAt).smul (hv x hx)).add
          (hb.continuous.continuousAt.smul ha.continuous.continuousAt)
      exact ((hsai x hx).continuousAt.comp hdc).congr (hg x hx).symm
    · exact hf.continuousAt.congr (hgf x hx).symm
  · by_cases hx : x ∈ tsupport b
    · rw [(hg x hx).eq_of_nhds]
      exact (hd x hx).2
    · rw [(hgf x hx).eq_of_nhds]
      exact hft x
  · intro x he
    by_cases hx : x ∈ tsupport b
    · refine ((hsai x hx).comp ?_).congr_of_eventuallyEq (hg x hx)
      rcases he with hfx | hb'
      · have hs : SmoothAt n v x := (interior_subset (hc hx)).1.comp hfx
        exact ((smoothAt_const.sub (hb x)).smul hs).add ((hb x).smul (ha x))
      · apply (ha x).congr_of_eventuallyEq
        filter_upwards [hb'] with y hy
        simp [d, hy]
    · rcases he with hfx | hb'
      · exact hfx.congr_of_eventuallyEq (hgf x hx)
      · exact (one_ne_zero (hb'.eq_of_nhds.symm.trans
          (image_eq_zero_of_notMem_tsupport hx))).elim

private theorem seq {α : Type*} {P : α → Prop} {a : α} (ha : P a)
    (R : ℕ → α → α → Prop) (h : ∀ i x, P x → ∃ y, P y ∧ R i x y) :
    ∃ u : ℕ → α, u 0 = a ∧ (∀ i, P (u i)) ∧ ∀ i, R i (u i) (u (i+1)) := by
  choose f hf hf' using h
  let u : ℕ → Subtype P :=
    Nat.rec ⟨a, ha⟩ (fun i x => ⟨f i x x.property, hf i x x.property⟩)
  exact ⟨fun i => (u i).val, rfl, fun i => (u i).property, fun i => hf' i _ (u i).property⟩

include E

variable [Unparameterized Y] [RegularModel Y n] [Boundaryless Y]

/-- Relative smooth approximation. -/
public theorem approx_smooth (hf : Continuous f) (hk : IsClosed k)
    (hfk : ∀ x ∈ k, SmoothAt n f x) (ht : IsOpen t) (hft : ∀ x, (x, f x) ∈ t) :
    ∃ g, Smooth n g ∧ (∀ x ∈ k, g =ᶠ[𝓝 x] f) ∧ ∀ x, (x, g x) ∈ t := by
  cases isEmpty_or_nonempty X
  · exact ⟨f, fun x => isEmptyElim x, fun x => isEmptyElim x, hft⟩
  have : Nonempty Y := Nonempty.map f inferInstance
  -- Bumps covering singular locus
  let s := {x | SmoothAt n f x}ᶜ
  have hs : IsClosed s := isOpen_smoothAt.isClosed_compl
  let U (c : Y) := kᶜ ∩ f ⁻¹' patch n c
  have hU c : IsOpen (U c) := hk.isOpen_compl.inter (isOpen_interior.preimage hf)
  obtain ⟨c, hc⟩ := hs.isLindelof.indexed_countable_subcover U hU fun x hx =>
    mem_iUnion.mpr ⟨f x, fun h => hx (hfk x h), center_mem_patch n _⟩
  obtain ⟨b, hb, hbU⟩ := smooth_bump_cover n hs (U ∘ c) (fun i => hU (c i)) hc
  -- Strengthened graph constraint W: keep each chart viable on the support
  -- of its corresponding bump. Open thanks to local finiteness.
  let bad (i : ℕ) := tsupport (b i) ×ˢ (patch n (c i))ᶜ
  let W := t \ ⋃ i, bad i
  have hW : IsOpen W := ht.sdiff
    ((b.locallyFinite_tsupport.prod_right _).isClosed_iUnion fun _ =>
      (isClosed_tsupport _).prod isOpen_interior.isClosed_compl)
  have hfW x : (x, f x) ∈ W := by
    refine ⟨hft x, fun h => ?_⟩
    obtain ⟨i, hx, h⟩ := mem_iUnion.mp h
    exact h (hbU i hx).2
  -- Apply one modification per chart, maintaining W
  let P (g : X → Y) := Continuous g ∧ ∀ x, (x, g x) ∈ W
  let R (i : ℕ) (g g' : X → Y) :=
    (∀ x ∉ tsupport (b i), g' =ᶠ[𝓝 x] g) ∧
    ∀ x, SmoothAt n g x ∨ (b i : X → ℝ) =ᶠ[𝓝 x] 1 → SmoothAt n g' x
  obtain ⟨u, h0, hP, hR⟩ := seq (show P f from ⟨hf, hfW⟩) R fun i g hg =>
    modify n hW (c i) (b i) (hb i) (fun x => ⟨b.nonneg i x, b.le_one i x⟩) hg.1 hg.2
      fun x hx => by
        by_contra h
        exact (hg.2 x).2 (mem_iUnion.mpr ⟨i, hx, h⟩)
  -- The sequence stabilizes locally, thanks again to local finiteness.
  -- Each point enters the smooth locus at some stage, since each plateau
  -- is swallowed at the associated step.
  have hlf : LocallyFinite fun i => {x | u (i+1) x ≠ u i x} :=
    b.locallyFinite_tsupport.subset fun i x hx => by
      by_contra h; exact hx ((hR i).1 x h).eq_of_nhds
  obtain ⟨g, hg⟩ := hlf.exists_forall_eventually_atTop_eventuallyEq
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ : ∃ i, SmoothAt n (u i) x := by
      by_cases h : SmoothAt n f x
      · exact ⟨0, h0.symm ▸ h⟩
      · exact ⟨b.ind x h + 1, (hR _).2 x (.inr (b.eventuallyEq_one x h))⟩
    have hux : ∀ᶠ j in atTop, SmoothAt n (u j) x := by
      filter_upwards [eventually_ge_atTop i] with j hj
      induction j, hj using Nat.le_induction with
      | base => exact hi
      | succ j _ ih => exact (hR j).2 x (.inl ih)
    obtain ⟨j, he, hj⟩ := ((hg x).and hux).exists
    exact hj.congr_of_eventuallyEq he.symm
  · intro x hx
    have he i : u i =ᶠ[𝓝 x] f := by
      induction i with
      | zero => rw [h0]
      | succ i ih => exact ((hR i).1 x (fun h => (hbU i h).1 hx)).trans ih
    obtain ⟨i, hi⟩ := (hg x).exists
    exact hi.symm.trans (he i)
  · intro x
    obtain ⟨i, hi⟩ := (hg x).exists
    rw [← hi.eq_of_nhds]
    exact ((hP i).2 x).1

end

variable {n : ℕ∞} [HasSmoothBumps n X] [SecondCountableTopology X] [Unparameterized Y] [RegularModel Y n] [Boundaryless Y]
include E

open scoped unitInterval

/-- Given a continuous homotopy with smooth endpoints, produce a smooth one.
We may constrain the image to an open subset. -/
public theorem approx_smooth_homotopy {H : I × X → Y} (h : Continuous H)
    (h₀ : Smooth n (fun x => H (0, x))) (h₁ : Smooth n (fun x => H (1, x)))
    {s : Set Y} (hs : IsOpen s) (hm : ∀ p, H p ∈ s) :
    ∃ F : ℝ × X → Y, Smooth n F ∧ (∀ p, F p ∈ s) ∧
      ((∀ x, F (0, x) = H (0, x)) ∧ ∀ x, F (1, x) = H (1, x)) := by
  let r (p : ℝ × X) := 3 * p.1 - 1
  let f (p : ℝ × X) := H (projIcc 0 1 zero_le_one (r p), p.2)
  have hr : Continuous r := (continuous_const.mul continuous_fst).sub continuous_const
  have hf : Continuous f := h.comp ((continuous_projIcc.comp hr).prodMk continuous_snd)
  have e₀ x : f =ᶠ[𝓝 (0, x)] (fun p => H (0, p.2)) := by
    filter_upwards [hr.continuousAt.eventually (Iic_mem_nhds
      (show r (0, x) < 0 by norm_num [r]))] with p hp
    exact congrArg (fun t => H (t, p.2)) (projIcc_of_le_left _ hp)
  have e₁ x : f =ᶠ[𝓝 (1, x)] (fun p => H (1, p.2)) := by
    filter_upwards [hr.continuousAt.eventually (Ici_mem_nhds
      (show 1 < r (1, x) by norm_num [r]))] with p hp
    exact congrArg (fun t => H (t, p.2)) (projIcc_of_right_le _ hp)
  let k : Set (ℝ × X) := Prod.fst ⁻¹' {0, 1}
  have hk : IsClosed k := ((finite_singleton (1:ℝ) |>.insert 0 |>.isClosed).preimage continuous_fst)
  have hfk : ∀ p ∈ k, SmoothAt n f p := by
    rintro ⟨t, x⟩ (h | h)
    · change t = 0 at h
      subst t
      exact ((h₀.comp smooth_snd) _).congr_of_eventuallyEq (e₀ x)
    · change t = 1 at h
      subst t
      exact ((h₁.comp smooth_snd) _).congr_of_eventuallyEq (e₁ x)
  obtain ⟨F, hF, e, hFs⟩ := approx_smooth n hf hk hfk
    (hs.preimage continuous_snd) (fun p => hm _)
  exact ⟨F, hF, hFs, fun x => ((e (0, x) (.inl rfl)).trans (e₀ x)).eq_of_nhds,
    fun x => ((e (1, x) (.inr rfl)).trans (e₁ x)).eq_of_nhds⟩

/-- If smooth maps are homotopic, they are smoothly homotopic. -/
public theorem exists_smooth_homotopy {f g : X → Y}
    (hf : Smooth n f) (hg : Smooth n g)
    (h : ContinuousMap.Homotopic ⟨f, hf.continuous⟩ ⟨g, hg.continuous⟩) :
    ∃ F : ℝ × X → Y, Smooth n F ∧ (∀ x, F (0, x) = f x) ∧ ∀ x, F (1, x) = g x := by
  obtain ⟨H⟩ := h
  have e₀ : (fun x => H (0, x)) = f := funext H.apply_zero
  have e₁ : (fun x => H (1, x)) = g := funext H.apply_one
  obtain ⟨F, hF, -, h₀, h₁⟩ := approx_smooth_homotopy H.continuous
    (n := n) (by rwa [e₀]) (by rwa [e₁]) isOpen_univ (fun _ => mem_univ _)
  exact ⟨F, hF, fun x => (h₀ x).trans (H.apply_zero x),
    fun x => (h₁ x).trans (H.apply_one x)⟩

end Yamabe.Manifolds

end OAI
