module

public import OAI.Yamabe.Surgery.Pants.SurfacePanels

namespace OAI

/-!
# Topology of doubled pants

The induced topology is also the quotient topology. We exploit the
description by two closed halves to prove panel images are open.
Continuity of the extended panels is also a closed-pasting argument:
check separately on the closed half and each outer edge strip (where
we reflect back into the closed half).

We also identify interior and boundary of the core, and show path
connectedness for these pants using convexity of the hexagon.
-/

public section

namespace Yamabe.Surgery.Pants.SurfaceTopology

open Filter Set Topology

local notation "B" => ℝ × ℝ

open Klein

variable {x y : B} {i j : Fin 3} {a a' : Pants} {b c : Bool}

open TopologicalSpace

/-! ## The panels on the two halves -/

theorem embedding : IsEmbedding inSpace :=
  ⟨⟨rfl⟩, fun _ _ h => ext_raw (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

theorem t2 : T2Space Pants := embedding.t2Space

attribute [local instance] t2

theorem secondCountable : SecondCountableTopology Pants := embedding.secondCountableTopology

theorem continuous_pt : Continuous coordinate := embedding.continuous.fst

theorem continuous_height (b : Bool) : Continuous (height b) :=
  continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_q i).add continuous_const)

theorem isClosed_side (b : Bool) : IsClosed (side b) :=
  isClosed_eq embedding.continuous.snd ((continuous_height b).comp continuous_pt)

theorem isClosed_edge (i : Fin 3) : IsClosed (edge i) :=
  isClosed_eq ((continuous_q i).comp continuous_pt) continuous_const

theorem continuousOn_panel_half (b : Bool) : ContinuousOn (panel b) half := by
  rw [embedding.isInducing.continuousOn_iff]
  apply (continuous_id.prodMk (continuous_height b)).continuousOn.congr
  intro x hx
  rw [Function.comp_apply, panel_half b hx]
  rfl

-- Quotient topology, as a neighbourhood criterion at the two closed sides.
theorem eventually_of_half {p : Pants → Prop}
    (hp : ∀ b, a ∈ side b → ∀ᶠ x in 𝓝 a.coordinate, x ∈ half → p (panel b x)) :
    ∀ᶠ a' in 𝓝 a, p a' := by
  have H : ∀ᶠ a' in 𝓝 a, ∀ b, a' ∈ side b → p a' := by
    apply eventually_all.mpr
    intro b
    by_cases ha : a ∈ side b
    · filter_upwards [continuous_pt.continuousAt.eventually (hp b ha)] with a' hp' ha'
      simpa only [panel_pt ha'] using hp' a'.coordinate_mem
    · filter_upwards [(isClosed_side b).isOpen_compl.mem_nhds ha] with _ h using fun h' => (h h').elim
  filter_upwards [H] with a' ha'
  obtain ⟨b, hb⟩ := exists_side a'
  exact ha' b hb

theorem isOpen_image_panel (b : Bool) {s : Set B} (hs : s ⊆ W) (ho : IsOpen s) :
    IsOpen (panel b '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨y, hy, he⟩
  show ∀ᶠ a' in 𝓝 a, a' ∈ panel b '' s
  apply eventually_of_half
  intro c hc
  have hx := half_subset_W a.coordinate_mem
  have he' : panel c a.coordinate = panel b y := by rw [panel_pt hc, he]
  by_cases hcb : c = b
  · subst c
    rw [injOn_panel b hx (hs hy) he']
    filter_upwards [ho.mem_nhds hy] with x hx' using fun _ => mem_image_of_mem _ hx'
  obtain ⟨i, hi, rfl⟩ := panel_overlap hcb hx (hs hy) he'
  have hd := W_subset_D hx
  filter_upwards [
    (contDiffAt_reflect i hd).continuousAt.preimage_mem_nhds (ho.mem_nhds hy),
    (contDiffAt_toSeam i hd).continuousAt.fst.eventually (gt_mem_nhds hi)] with x hr hi' hx'
  refine ⟨reflect i x, hr, ?_⟩
  have : (!b) = c := by revert hcb; cases b <;> cases c <;> decide
  rw [panel_reflect b (half_subset_W hx') hi', this]

theorem continuousOn_panel (b : Bool) : ContinuousOn (panel b) W := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  intro s hs
  show ∀ᶠ y in 𝓝 x, panel b y ∈ s
  have hd := W_subset_D hx
  have Hhalf : ∀ᶠ y in 𝓝 x, y ∈ half → panel b y ∈ s := by
    by_cases hb : x ∈ half
    · rw [← eventually_nhdsWithin_iff]
      exact continuousOn_panel_half b x hb hs
    obtain ⟨i, hi⟩ : ∃ i, q i x < -1 := by by_contra! h; exact hb ⟨hx.1, h⟩
    filter_upwards [(continuous_q i).continuousAt.eventually (gt_mem_nhds hi)] with y hi' hy
    exact (not_le_of_gt hi' (hy.2 i)).elim
  have Hover : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ W → (toSeam i y).1 ≤ 0 → panel b y ∈ s := by
    rw [eventually_all]
    intro i
    by_cases hi : (toSeam i x).1 ≤ 0
    · rw [panel_over_eq b hx hi] at hs
      have hr : ∀ᶠ z in 𝓝 (reflect i x), z ∈ half → panel (!b) z ∈ s := by
        rw [← eventually_nhdsWithin_iff]
        exact continuousOn_panel_half _ _ (reflect_mem_half hx hi) hs
      filter_upwards [(contDiffAt_reflect i hd).continuousAt.eventually hr] with y hr' hy hi'
      rw [panel_over_eq b hy hi']
      exact hr' (reflect_mem_half hy hi')
    · filter_upwards [
        (contDiffAt_toSeam i hd).continuousAt.fst.eventually (lt_mem_nhds (not_le.mp hi))
      ] with y hp _ hi'
      exact (not_le_of_gt hp hi').elim
  filter_upwards [isOpen_W.mem_nhds hx, Hhalf, Hover] with y hy hh he
  by_cases hb : y ∈ half
  · exact hh hb
  · exact he _ hy (overEdge_spec hy hb).le

theorem continuous_symm (σ : Equiv.Perm (Fin 3)) (f : Bool) : Continuous (symm σ f) := by
  rw [continuous_iff_continuousAt]
  intro a s hs
  show ∀ᶠ a' in 𝓝 a, symm σ f a' ∈ s
  apply eventually_of_half
  intro b ha
  have hs' : s ∈ 𝓝 (panel (xor f b) (sym σ a.coordinate)) := by
    rwa [← symm_panel_half σ f b a.coordinate_mem, panel_pt ha]
  have hm : sym σ a.coordinate ∈ W := half_subset_W ((sym_mem_half σ _).mpr a.coordinate_mem)
  have h : ∀ᶠ y in 𝓝 (sym σ a.coordinate), panel (xor f b) y ∈ s :=
    (continuousOn_panel _).continuousAt (isOpen_W.mem_nhds hm) hs'
  filter_upwards [(contDiff_sym σ).continuous.continuousAt.eventually h] with x hx hx'
  rwa [symm_panel_half _ _ _ hx']

theorem locallyCompact : LocallyCompactSpace Pants := by
  have : WeaklyLocallyCompactSpace Pants := by
    constructor
    intro a
    obtain ⟨b, x, hx, rfl⟩ := exists_panel a
    obtain ⟨K, hK, hxK, hKW⟩ := exists_compact_subset isOpen_W (half_subset_W hx)
    refine ⟨panel b '' K,
      hK.image_of_continuousOn ((continuousOn_panel b).mono hKW), ?_⟩
    have ho := isOpen_image_panel b (interior_subset.trans hKW) isOpen_interior
    exact mem_of_superset (ho.mem_nhds (mem_image_of_mem _ hxK)) (image_mono interior_subset)
  infer_instance

/-! ## Core: interior and boundary -/

theorem isCompact_core : IsCompact core := by
  have he : core = ⋃ b : Bool, (panel b '' hex) := by
    simp only [image_hex]
    ext a
    obtain ⟨b, hb⟩ := exists_side a
    rw [mem_iUnion]
    exact ⟨fun h => ⟨b, hb, h⟩, by rintro ⟨_, h⟩; exact h.2⟩
  rw [he]
  exact isCompact_iUnion fun b =>
    isCompact_hex.image_of_continuousOn ((continuousOn_panel_half b).mono hex_subset_half)

theorem isClosed_core : IsClosed core := isCompact_core.isClosed

theorem radial_eventually (b : Bool) (hx : x ∈ W) {p : Pants → Prop}
    (hp : ∀ᶠ a in 𝓝 (panel b x), p a) :
    ∀ᶠ r : ℝ in 𝓝 1, 0 ≤ r ∧ r • x ∈ W ∧ p (panel b (r • x)) := by
  have ht : Tendsto (fun r : ℝ => r • x) (𝓝 1) (𝓝 x) := by
    have hc : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
    simpa only [one_smul] using hc.tendsto 1
  have hx' := isOpen_W.mem_nhds hx
  exact (le_mem_nhds zero_lt_one).and (ht.eventually
    (Eventually.and hx' (((continuousOn_panel b).continuousAt hx').eventually hp)))

theorem panel_interior_core_iff (b : Bool) {x : B} (hx : x ∈ W) :
    panel b x ∈ interior core ↔ ∀ i, q i x < 1 := by
  constructor
  · intro hi i
    obtain ⟨r, hr, hr0, hrx, hp⟩ := ((frequently_gt_nhds (1:ℝ)).and_eventually
      (radial_eventually b hx (p := fun a => a ∈ core) (mem_interior_iff_mem_nhds.mp hi))).exists
    have hle := (panel_core_iff b hrx).mp hp i
    rw [q_smul] at hle
    exact lt_of_not_ge fun h => (mul_le_mul_of_nonneg_left h hr0).trans hle |>.not_gt (by simpa)
  · intro h
    let s : Set B := {x | ∀ i, q i x < 1}
    have ho : IsOpen s := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      show ∀ᶠ z in 𝓝 y, ∀ i, q i z < 1
      exact eventually_all.mpr fun i => (continuous_q i).continuousAt.eventually (gt_mem_nhds (hy i))
    have ho' := isOpen_image_panel b inter_subset_left (isOpen_W.inter ho)
    refine interior_maximal ?_ ho' ⟨x, ⟨hx, h⟩, rfl⟩
    rintro _ ⟨y, ⟨hy, hs⟩, rfl⟩
    exact (panel_core_iff b hy).mpr fun i => (hs i).le

theorem panel_frontier_core_iff (b : Bool) {x : B} (hx : x ∈ W) :
    panel b x ∈ frontier core ↔ ∃ i, q i x = 1 := by
  rw [isClosed_core.frontier_eq, Set.mem_sdiff, panel_core_iff b hx, panel_interior_core_iff b hx]
  constructor
  · rintro ⟨hc, hi⟩
    push Not at hi
    obtain ⟨i, hi⟩ := hi
    exact ⟨i, le_antisymm (hc i) hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun j => ?_, fun h => hi.not_lt (h i)⟩
    by_cases hj : j = i
    · subst j; exact hi.le
    have hd := W_subset_D hx
    have hz := (toCuff_zero i hd).mpr hi
    exact (toCuff_nonneg j hd).mp
      (width_pos.trans ((toCuff_apart hd (hz.trans_lt width_pos)).2 j hj)).le

theorem mem_interior_core {a : Pants} : a ∈ interior core ↔ ∀ i, q i a.coordinate < 1 := by
  obtain ⟨b, ha⟩ := exists_side a
  simpa only [panel_pt ha] using panel_interior_core_iff b (half_subset_W a.coordinate_mem)

theorem mem_frontier_core {a : Pants} : a ∈ frontier core ↔ ∃ i, q i a.coordinate = 1 := by
  obtain ⟨b, ha⟩ := exists_side a
  simpa only [panel_pt ha] using panel_frontier_core_iff b (half_subset_W a.coordinate_mem)

theorem symm_mem_interior_core (σ : Equiv.Perm (Fin 3)) (f : Bool) (a : Pants) :
    symm σ f a ∈ interior core ↔ a ∈ interior core := by
  rw [mem_interior_core, mem_interior_core, pt_symm, ← σ.forall_congr_right]
  simp only [q_sym]

theorem closure_interior_core : closure (interior core) = core := by
  refine subset_antisymm (closure_minimal interior_subset isClosed_core) ?_
  intro a ha
  obtain ⟨b, x, hx, rfl⟩ := exists_panel a
  have hx' := half_subset_W hx
  have hle := (panel_core_iff b hx').mp ha
  rw [mem_closure_iff_frequently]
  intro hp
  obtain ⟨r, hr, hr0, hrx, hi⟩ := ((frequently_lt_nhds (1:ℝ)).and_eventually
    (radial_eventually b hx' hp)).exists
  apply hi
  rw [panel_interior_core_iff b hrx]
  intro i
  rw [q_smul]
  exact (mul_le_mul_of_nonneg_left (hle i) hr0).trans_lt (by simpa)

/-! ## Path connectedness -/

-- The same proof works for the core, its interior, and all extended pants:
-- connect on each side to a common point of edge 0.

noncomputable def earMid : B := (-1, 1/2)

theorem seamChartMid_val (i : Fin 3) : -1 ≤ q i earMid ∧ q i earMid < 1 := by
  unfold q earMid
  split_ifs <;> norm_num

theorem seamChartMid_hex : earMid ∈ hex :=
  fun i => abs_le.mpr ⟨(seamChartMid_val i).1, (seamChartMid_val i).2.le⟩

theorem double_pc {s : Set B} (hs : s ⊆ half) (he : earMid ∈ s) (hpc : IsPathConnected s) :
    IsPathConnected (coordinate ⁻¹' s) := by
  have hsub (b : Bool) : panel b '' s ⊆ coordinate ⁻¹' s := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [mem_preimage, pt_panel b (hs hx)]
  refine ⟨panel false earMid, hsub false ⟨_, he, rfl⟩, ?_⟩
  intro a ha
  obtain ⟨b, hb⟩ := exists_side a
  have hpb := hpc.image' ((continuousOn_panel_half b).mono hs)
  have heq := (panel_eq_panel_half b false (hs he) (hs he)).mpr
    ⟨rfl, Or.inr ⟨0, by simp [q, earMid]⟩⟩
  exact (hpb.joinedIn _ ⟨_, he, heq⟩ _ ⟨_, ha, panel_pt hb⟩).mono (hsub b)

theorem pc_hex : IsPathConnected hex := convex_hex.isPathConnected ⟨_, zero_mem_hex⟩

theorem isPathConnected_core :
    IsPathConnected core := double_pc hex_subset_half seamChartMid_hex pc_hex

theorem isPathConnected_interior_core : IsPathConnected (interior core) := by
  let s := {x ∈ hex | ∀ i, q i x < 1}
  have he : earMid ∈ s := ⟨seamChartMid_hex, fun i => (seamChartMid_val i).2⟩
  have hc : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    refine ⟨convex_hex hx.1 hy.1 ha hb hab, fun i => ?_⟩
    rw [q_add, q_smul, q_smul]
    exact convex_Iio (𝕜 := ℝ) (1:ℝ) (hx.2 i) (hy.2 i) ha hb hab
  have hs : interior core = coordinate ⁻¹' s := by
    ext a
    exact ⟨fun h => ⟨(interior_subset h : a ∈ core), mem_interior_core.mp h⟩,
      fun h => mem_interior_core.mpr h.2⟩
  rw [hs]
  exact double_pc (fun _ h => hex_subset_half h.1) he (hc.isPathConnected ⟨_, he⟩)

-- Every point of the half outside the hex lies on an external collar
-- and thus can be joined back along a radial segment in cuff coordinates.
theorem pc_half : IsPathConnected half := by
  refine ⟨0, half0, ?_⟩
  intro x hx
  have join {y : B} (hy : y ∈ hex) : JoinedIn half 0 y :=
    (pc_hex.joinedIn _ zero_mem_hex _ hy).mono hex_subset_half
  by_cases hh : x ∈ hex
  · exact join hh
  obtain ⟨i, hi⟩ : ∃ i, 1 < q i x := by
    by_contra! h
    exact hh fun i => abs_le.mpr ⟨hx.2 i, h i⟩
  let w := toCuff i x
  have he : fromCuff i w = x := fromCuff_toCuff i hx.1.1
  have hn : w.1 < 0 := lt_of_not_ge fun h => hi.not_ge ((toCuff_nonneg i hx.1.1).mp h)
  have hw := hn.trans width_pos
  obtain ⟨hl, ht⟩ := (fromCuff_mem_half i hw).mp (by rwa [he])
  let f (r : ℝ) := fromCuff i (r, w.2)
  have hf : Continuous f := (contDiff_fromCuff i).continuous.comp (continuous_id.prodMk continuous_const)
  have hy : f 0 ∈ hex := (fromCuff_mem_hex i (w := (0, w.2)) width_pos).mpr ⟨le_rfl, ht⟩
  apply (join hy).trans
  have hpc := (convex_Icc (𝕜 := ℝ) w.1 0).isPathConnected ⟨_, left_mem_Icc.mpr hn.le⟩
  have hj := (hpc.joinedIn 0 (right_mem_Icc.mpr hn.le) w.1 (left_mem_Icc.mpr hn.le)).map hf.continuousOn
  rw [show f w.1 = x from he] at hj
  apply hj.mono
  rintro _ ⟨r, hr, rfl⟩
  exact (fromCuff_mem_half i (w := (r, w.2)) (hr.2.trans_lt width_pos)).mpr ⟨hl.trans_le hr.1, ht⟩

theorem pathConnected : PathConnectedSpace Pants := by
  have he : (@coordinate ⁻¹' half) = univ := eq_univ_of_forall fun a => a.coordinate_mem
  rw [pathConnectedSpace_iff_univ, ← he]
  exact double_pc Subset.rfl (hex_subset_half seamChartMid_hex) pc_half

end Yamabe.Surgery.Pants.SurfaceTopology

namespace Yamabe.Surgery.Pants

attribute [instance]
  SurfaceTopology.t2 SurfaceTopology.secondCountable SurfaceTopology.locallyCompact SurfaceTopology.pathConnected

export SurfaceTopology (
  continuous_pt
  exists_side
  side_other
  edge_subset_side
  disjoint_edge
  isClosed_side
  isClosed_edge
  panel_mem_side
  pt_panel
  panel_pt
  image_half
  exists_panel
  panel_eq_panel_half
  half_subset_W
  W_subset_D
  isOpen_W
  fromCuff_mem_W
  fromSeam_mem_W
  reflect_mem_W
  reflect_mem_half
  continuousOn_panel
  injOn_panel
  isOpen_image_panel
  panel_reflect
  panel_overlap
  panel_side_iff
  panel_side_other_iff
  panel_edge_iff
  panel_core_iff
  panel_interior_core_iff
  panel_frontier_core_iff
  toCuff_panel
  toSeam_panel
  image_hex
  isCompact_core
  isClosed_core
  isPathConnected_core
  isPathConnected_interior_core
  closure_interior_core
  mem_core_iff
  mem_interior_core
  mem_frontier_core
  sym_mem_W
  symm_panel
  pt_symm
  symm_id
  symm_comp
  symm_left
  symm_right
  symm_mem_side
  symm_mem_edge
  symm_mem_core
  symm_mem_interior_core
  continuous_symm
)

end Yamabe.Surgery.Pants

end

end OAI
