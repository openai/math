module

public import OAI.Yamabe.Continuation.StratumExtension
public import OAI.Yamabe.Cohomology.Trace
import OAI.Yamabe.Cohomology.PoincareDuality
import OAI.Yamabe.Continuation.StratumRemoval
import OAI.Yamabe.Cohomology.ClosedExtension

namespace OAI

/-!
# Cohomology by induction on strata
-/

noncomputable section

namespace Yamabe.Continuation.StratumInduction.InductionData
open Set Topology TopologicalSpace Cohomology.AlexanderSpanier StratumRemoval

variable {gr : ℕ → ℤ} {k : ℕ}

/-! ## Restrictions to regular strata -/

section
variable {s t : StratifiedSpace gr}

private def includeStratum (s : StratifiedSpace gr) (k) : C(s.regularStratum k, s.X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private abbrev restrictStratum (s : StratifiedSpace gr) (k : ℕ) :=
    cochainComplex.pull (includeStratum s k)

/-- Closed set of codes ≥ k. -/
private def higherStrata (s : StratifiedSpace gr) (k : ℕ) := {x | k ≤ s.stratumIndex x}

private theorem higherStrata_closed (s : StratifiedSpace gr) (k : ℕ) : IsClosed
    (higherStrata s k) := by
  cases k with
  | zero => simp [higherStrata]
  | succ k =>
    apply isOpen_compl_iff.mp
    convert s.upper k using 1
    ext x; simp [higherStrata]

/-- Support on codes ≤ k. -/
private def SupportedBelow (s : StratifiedSpace gr) (k : ℕ) (b : cochainComplex s.X) :=
  ∀ x ∈ supp b, s.stratumIndex x ≤ k

/-- On codes ≥ k, support has code k and is regular. -/
private def RegularSupport (s : StratifiedSpace gr) (k : ℕ) (b : cochainComplex s.X) :=
  supp b ∩ higherStrata s k ⊆ range (includeStratum s k)

private theorem RegularSupport.compact {b : cochainComplex s.X} (hb : RegularSupport s k b)
    (hc : IsCompact (supp b)) : IsCompact (supp (restrictStratum s k b)) := by
  have he : IsInducing (includeStratum s k) := IsEmbedding.subtypeVal.isInducing
  refine ((he.isCompact_preimage_iff hb).2 (hc.inter_right (higherStrata_closed s k))).of_isClosed_subset
    (isClosed_supp _) ?_
  intro x hx
  exact ⟨supp_pull _ _ hx, le_of_eq x.property.1.symm⟩

private def inclusion (m : Stabilization s t) : C(s.X, t.X) :=
  ⟨m.i, m.embedding.continuous⟩

private def coord (m : Stabilization s t) : C(t.X, m.E) :=
  ⟨m.f, m.continuous⟩

private theorem pull_res {m : Stabilization s t} (T : cochainComplex t.X) :
    cochainComplex.pull (iMap m k) (restrictStratum t k T) = restrictStratum s k (cochainComplex.pull (inclusion m) T) :=
  (cochainComplex.pull_comp _ _ _).symm.trans (cochainComplex.pull_comp (inclusion m) (includeStratum s k) T)

/-- Fiber support control needed by trace cut and killing via PD. -/
private theorem RegularSupport.slice {b : cochainComplex s.X} {B : cochainComplex t.X}
    (hb : RegularSupport s k b)
    (hc : IsCompact (supp b)) (m : Stabilization s t) (he : m.i ⁻¹' supp B ⊆ supp b) :
    IsCompact (supp (restrictStratum t k B) ∩ {y | fMap m k y = 0}) ∧
      supp (restrictStratum t k B) ∩ {y | fMap m k y = 0} ⊆ range (m.inc k) := by
  let K := (includeStratum s k) ⁻¹' (supp b ∩ higherStrata s k)
  have hj : IsInducing (includeStratum s k) := IsEmbedding.subtypeVal.isInducing
  have hK : IsCompact K := (hj.isCompact_preimage_iff hb).2 (hc.inter_right (higherStrata_closed s k))
  have hsub : supp (restrictStratum t k B) ∩ {y | fMap m k y = 0} ⊆ iMap m k '' K := by
    rintro y ⟨hy, h0⟩
    obtain ⟨x, hx⟩ : y.val ∈ range m.i := by rw [m.image]; exact h0
    have hxk : x ∈ supp b ∩ higherStrata s k := by
      refine ⟨he ?_, ?_⟩
      · rw [mem_preimage, hx]; exact supp_pull _ _ hy
      · show k ≤ s.stratumIndex x
        rw [← m.preserves_index, hx, y.property.1]
    obtain ⟨u, rfl⟩ := hb hxk
    exact ⟨u, hxk, Subtype.ext hx⟩
  exact ⟨(hK.image (iMap m k).continuous).of_isClosed_subset
    ((isClosed_supp _).inter (isClosed_eq (fMap m k).continuous continuous_const)) hsub,
    hsub.trans (image_subset_range _ _)⟩

end

/-! ## Positions and their transport -/

variable {G : InductionData} {s t : StratifiedSpace G.grading}

private def topTrace (G : InductionData) (s : StratifiedSpace G.grading) :=
  (s.atlas 0 (by rw [G.top]; decide)).trace

/-- A compactly supported cochain of degree n whose coboundary is supported
in the regular stratum 0 and has nonzero trace there. -/
private structure SupportedClass (G : InductionData) (s : StratifiedSpace G.grading)
    (b : cochainComplex s.X) : Prop where
  deg : (cochainComplex s.X).HasDegree s.n b
  cp : IsCompact (supp b)
  regularSupport : RegularSupport s 0 ((cochainComplex s.X).d b)
  tr : topTrace G s (restrictStratum s 0 ((cochainComplex s.X).d b)) ≠ 0

private structure ExtendedCochain (m : Stabilization s t) (b : cochainComplex s.X)
    (B : cochainComplex t.X) : Prop where
  deg : (cochainComplex t.X).HasDegree s.n B
  pull : cochainComplex.pull (inclusion m) B = b
  safe : m.i ⁻¹' supp B ⊆ supp b
  safe_d : m.i ⁻¹' supp ((cochainComplex t.X).d B) ⊆ supp ((cochainComplex s.X).d b)

/-- Extend using Alexander–Spanier extension with local support. -/
private theorem exists_extension (m : Stabilization s t) {b : cochainComplex s.X}
    (hb : SupportedClass G s b) :
    ∃ B, ExtendedCochain m b B := by
  have hi : IsClosedEmbedding (inclusion m) := by
    change IsClosedEmbedding m.i
    refine ⟨m.embedding, ?_⟩
    rw [m.image]
    exact isClosed_eq m.continuous continuous_const
  obtain ⟨B, hp, hb, hd, _, hg⟩ := hb.deg.extend hi isOpen_univ (subset_univ _)
  exact ⟨B, hg, hp, hb, hd⟩

private def suspend (m : Stabilization s t) (B : cochainComplex t.X) : cochainComplex t.X :=
  B * cochainComplex.pull (coord m) (thom m.o 0)

private theorem d_suspend (m : Stabilization s t) (B : cochainComplex t.X) :
    (cochainComplex t.X).d (suspend m B) = suspend m ((cochainComplex t.X).d B) := by
  simp only [suspend, cochainComplex.d_mul, cochainComplex.d_pull, d_thom, map_zero, mul_zero, add_zero]

private theorem res_suspend (m : Stabilization s t) (k : ℕ) (B : cochainComplex t.X) :
    restrictStratum t k (suspend m B) = restrictStratum t k B * cochainComplex.pull (fMap m k) (thom m.o 0) := by
  have hf : fMap m k = (coord m).comp (includeStratum t k) := rfl
  rw [hf, cochainComplex.pull_comp, suspend, map_mul]

private theorem supp_suspend {m : Stabilization s t} {b : cochainComplex s.X} {B : cochainComplex t.X}
    (he : m.i ⁻¹' supp B ⊆ supp b) : supp (suspend m B) ⊆ m.i '' supp b := by
  intro y hy
  obtain ⟨hB, hT⟩ := supp_mul _ _ hy
  obtain ⟨x, rfl⟩ : y ∈ range m.i := by
    rw [m.image]
    exact supp_thom _ _ (supp_pull _ _ hT)
  exact ⟨x, he hB, rfl⟩

private theorem RegularSupport.susp {m : Stabilization s t} {b : cochainComplex s.X}
    {B : cochainComplex t.X} (hb : RegularSupport s k b)
    (he : m.i ⁻¹' supp B ⊆ supp b) : RegularSupport t k (suspend m B) := by
  rintro y ⟨hy, hyk⟩
  obtain ⟨x, hx, rfl⟩ := supp_suspend he hy
  have hxk : k ≤ s.stratumIndex x := by rw [← m.preserves_index]; exact hyk
  obtain ⟨u, rfl⟩ := hb ⟨hx, hxk⟩
  exact ⟨m.inc k u, rfl⟩

/-- Transport along a move. -/
private theorem SupportedClass.susp {m : Stabilization s t} {b : cochainComplex s.X}
    {B : cochainComplex t.X}
    (hb : SupportedClass G s b) (hB : ExtendedCochain m b B) :
    SupportedClass G t (suspend m B) where
  deg := by rw [m.shift]; exact hB.deg.mul ((is_thom m.o 0).A_pull _)
  cp := (hb.cp.image m.embedding.continuous).of_isClosed_subset (isClosed_supp _)
    (supp_suspend hB.safe)
  regularSupport := by rw [d_suspend]; exact hb.regularSupport.susp hB.safe_d
  tr := by
    rw [d_suspend, res_suspend]
    obtain ⟨hc, hr⟩ := hb.regularSupport.slice (compactSupport.d hb.cp) m hB.safe_d
    have hi : Function.Injective (iMap m 0) := fun _ _ h =>
      Subtype.ext (m.embedding.injective (congrArg Subtype.val h))
    have hg : 0 ≤ G.grading 0 := by rw [G.top]; decide
    have : MetrizableSpace (s.regularStratum 0) := IsEmbedding.subtypeVal.metrizableSpace
    have : MetrizableSpace (t.regularStratum 0) := IsEmbedding.subtypeVal.metrizableSpace
    have he := (s.atlas 0 hg).tr_gysin (t.atlas 0 hg)
      (iMap m 0) (fMap m 0) m.o (m.product 0 hg) hi
      (restrictStratum t 0 ((cochainComplex _).d B)) (by simp [restrictStratum, cochainComplex.d_pull]) hc hr
    rw [topTrace, he, pull_res, ← cochainComplex.d_pull, hB.pull]
    exact hb.tr

private theorem SupportedClass.not_regularSupport_zero {b : cochainComplex s.X}
    (hb : SupportedClass G s b) :
    ¬ RegularSupport s 0 b := by
  intro h
  apply hb.tr
  rw [← cochainComplex.d_pull]
  have : MetrizableSpace (s.regularStratum 0) := IsEmbedding.subtypeVal.metrizableSpace
  exact TraceAtlas.tr_d _ (h.compact hb.cp)

/-- On sufficiently high codes db has no support. -/
private theorem SupportedClass.away {b : cochainComplex s.X} (hb : SupportedClass G s b) (k : ℕ) :
    Disjoint (supp ((cochainComplex s.X).d b)) (higherStrata s (k + 1)) := by
  rw [disjoint_left]
  intro x hx hxk
  obtain ⟨u, rfl⟩ := hb.regularSupport ⟨hx, Nat.zero_le _⟩
  change k + 1 ≤ s.stratumIndex u.val at hxk
  rw [u.property.1] at hxk
  exact Nat.not_succ_le_zero _ hxk

private theorem SupportedClass.cycle {b : cochainComplex s.X} (hb : SupportedClass G s b) (k : ℕ) :
    (cochainComplex (s.regularStratum (k + 1))).d (restrictStratum s (k + 1) b) = 0 := by
  rw [cochainComplex.d_pull]
  refine supp_eq_empty.mp (eq_empty_of_forall_notMem fun x hx => ?_)
  exact disjoint_left.mp (hb.away k) (supp_pull _ _ hx) (le_of_eq x.property.1.symm)

private theorem ExtendedCochain.miss {m : Stabilization s t} {b : cochainComplex s.X}
    {B : cochainComplex t.X}
    (hB : ExtendedCochain m b B) (hb : SupportedClass G s b) (k : ℕ) :
    Disjoint (supp ((cochainComplex _).d (restrictStratum t (k + 1) B))) {y | fMap m (k + 1) y = 0} := by
  rw [cochainComplex.d_pull, disjoint_left]
  intro y hy h0
  obtain ⟨x, hx⟩ : y.val ∈ range m.i := by rw [m.image]; exact h0
  refine disjoint_left.mp (hb.away k) (show x ∈ _ from ?_) ?_
  · apply hB.safe_d
    rw [mem_preimage, hx]
    exact supp_pull _ _ hy
  · show k + 1 ≤ s.stratumIndex x
    rw [← m.preserves_index, hx, y.property.1]

/-! ## Lowering the bound on support by a correction -/

private def includeHigherStrata (s : StratifiedSpace gr) (k : ℕ) :
    C(s.regularStratum k, higherStrata s k) :=
  ⟨fun x => ⟨x.val, le_of_eq x.property.1.symm⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem isOpen_inclusion_higherStrata (s : StratifiedSpace gr) (k : ℕ) :
    IsOpenEmbedding (includeHigherStrata s k) := by
  obtain ⟨V, hV, hreg⟩ := s.regular_open k
  have hr (x : s.X) (hx : s.stratumIndex x = k) : x ∈ V ↔ s.regular x :=
    Set.ext_iff.mp hreg ⟨x, hx⟩
  refine ⟨IsEmbedding.of_comp (includeHigherStrata s k).continuous
    continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
  convert! ((s.upper k).inter hV).preimage (continuous_subtype_val (p := higherStrata s k)) using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨le_of_eq y.property.1, (hr _ y.property.1).mpr y.property.2⟩
  · rintro ⟨hk, hv⟩
    have hx : s.stratumIndex x.val = k := le_antisymm hk x.property
    exact ⟨⟨_, hx, (hr _ hx).mp hv⟩, rfl⟩

/-- Excision of support from codes ≥k + 1 using compactly supported
primitive on M(k + 1). -/
private theorem SupportedClass.lower {b : cochainComplex s.X} (hb : SupportedClass G s b) (k : ℕ)
    (hr : RegularSupport s (k + 1) b)
    (ha : ∃ a, IsCompact (supp a) ∧ (cochainComplex _).d a = restrictStratum s (k + 1) b) :
    ∃ c, SupportedClass G s c ∧ SupportedBelow s k c := by
  suffices ∃ c : cochainComplex s.X, IsCompact (supp c) ∧ (cochainComplex s.X).d c = (cochainComplex s.X).d b ∧
      Disjoint (supp c) (higherStrata s (k + 1)) by
    obtain ⟨c, hcp, hc, hdis⟩ := this
    have hd : (cochainComplex s.X).d ((cochainComplex s.X).p s.n c) = (cochainComplex s.X).d b := by
      rw [RationalComplex.d_project, hc]
      exact hb.deg.d.eq
    refine ⟨_, ⟨RationalComplex.hasDegree_p .., hcp.of_isClosed_subset (isClosed_supp _) (supp_p ..),
      hd.symm ▸ hb.regularSupport, hd.symm ▸ hb.tr⟩, ?_⟩
    exact fun x hx => le_of_not_gt (disjoint_left.mp hdis (supp_p _ _ hx))
  let Y := higherStrata s (k + 1)
  let i : C(Y, s.X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsClosedEmbedding i := (higherStrata_closed _ _).isClosedEmbedding_subtypeVal
  -- Primitive on the closed deep subset, via open extension
  obtain ⟨p, hp, hd⟩ : ∃ p, compactSupport p ∧ (cochainComplex _).d p = cochainComplex.pull i b := by
    obtain ⟨a, hc, ha⟩ := ha
    let f := includeHigherStrata s (k + 1)
    have hf : IsOpenEmbedding f := isOpen_inclusion_higherStrata _ _
    have he : (cochainComplex _).d a = cochainComplex.pull f (cochainComplex.pull i b) :=
      ha.trans (cochainComplex.pull_comp i f b)
    refine ⟨_, compactSupport.push hc hf, ?_⟩
    rw [cochainComplex.d_push hf (compactSupport.closed hc _), he, cochainComplex.push_pull hf]
    intro x hx
    obtain ⟨y, hy⟩ := hr (a := x.val) ⟨supp_pull _ _ hx, x.property⟩
    exact ⟨y, Subtype.ext hy⟩
  -- Closed extension against b, in compact support
  obtain ⟨K, hK, hK'⟩ := exists_compact_superset ((hp.isCompact.image i.continuous).union hb.cp)
  have hu : supp p ∪ i ⁻¹' supp b ⊆ i ⁻¹' interior K := by
    rintro x (hx | hx)
    · exact hK' (Or.inl ⟨x, hx, rfl⟩)
    · exact hK' (Or.inr hx)
  obtain ⟨q, _, hn, _, hs⟩ := cochainComplex.extend_d hi hd
    (fun x hx => disjoint_left.mp (hb.away k) hx x.property)
    isOpen_interior hu
  have hq : compactSupport q := compactSupport.of_subset hK (hs.trans interior_subset)
  -- Subtract correction
  refine ⟨_, compactSupport.sub hb.cp hq.d, by simp, disjoint_right.mpr ?_⟩
  intro x hx
  exact notMem_supp.mpr (GermEq.sub_zero.mpr (hn ⟨x, hx⟩).symm)

/-! ## Induction through the strata -/

/-- Suspension along a move (chosen to kill a class), then correction. -/
private theorem step {b : cochainComplex s.X} (hs : G.admissible s) (hb : SupportedClass G s b)
    (k : ℕ)
    (hr : RegularSupport s (k + 1) b) :
    ∃ t, G.admissible t ∧ ∃ c, SupportedClass G t c ∧ SupportedBelow t k c := by
  obtain ⟨t, ht, m, hkill⟩ := G.remove_stratum s hs (k + 1) (by omega) (restrictStratum s (k + 1) b)
    (hr.compact hb.cp) (hb.cycle k)
  obtain ⟨B, hB⟩ := exists_extension m hb
  refine ⟨t, ht, (hb.susp hB).lower k (hr.susp hB.safe) ?_⟩
  rw [res_suspend]
  obtain ⟨hcp, himg⟩ := hr.slice hb.cp m hB.safe
  exact hkill (restrictStratum t (k + 1) B) (hB.deg.A_pull _) (by
    rw [pull_res, hB.pull]) (hB.miss hb k) hcp himg

/-- If k bounds the support's codes, we can put the position in ready form for k. -/
private theorem stabilize_supportedClass {b : cochainComplex s.X} (hs : G.admissible s)
    (hb : SupportedClass G s b) (k : ℕ)
    (hl : SupportedBelow s k b) :
    ∃ t, G.admissible t ∧ ∃ c, SupportedClass G t c ∧ RegularSupport t k c := by
  let K := supp b ∩ higherStrata s k
  have hK : ∀ x ∈ K, s.stratumIndex x = k :=
    fun x hx => le_antisymm (hl x hx.1) hx.2
  obtain ⟨t, ht, m, hreg⟩ :=
    G.stabilize s hs k K hK (hb.cp.inter_right (higherStrata_closed s k))
  obtain ⟨B, hB⟩ := exists_extension m hb
  refine ⟨t, ht, _, hb.susp hB, ?_⟩
  rintro y ⟨hy, hyk⟩
  obtain ⟨x, hx, rfl⟩ := supp_suspend hB.safe hy
  have hxk : x ∈ K := ⟨hx, by show k ≤ s.stratumIndex x; rw [← m.preserves_index]; exact hyk⟩
  exact ⟨⟨_, (m.preserves_index _).trans (hK x hxk), hreg x hxk⟩, rfl⟩

private theorem impossible {b : cochainComplex s.X} (hs : G.admissible s)
    (hb : SupportedClass G s b) (k : ℕ)
    (hl : SupportedBelow s k b) : False := by
  induction k generalizing s with
  | zero =>
    obtain ⟨t, _, _, hp, h⟩ := stabilize_supportedClass hs hb _ hl
    exact hp.not_regularSupport_zero h
  | succ k ih =>
    obtain ⟨t, ht, _, hp, h⟩ := stabilize_supportedClass hs hb _ hl
    obtain ⟨u, hu, _, hp', h'⟩ := step ht hp _ h
    exact ih hu hp' h'

/-- The induction on strata theorem. If a compactly supported cochain of degree n
has coboundary supported in the regular stratum 0, then the trace there
of this coboundary vanishes, as if there were no lower strata. -/
public theorem trace_zero (G : InductionData) (s : StratifiedSpace G.grading)
    (hs : G.admissible s) (b : cochainComplex s.X)
    (hp : (cochainComplex s.X).HasDegree s.n b)
    (hc : IsCompact (supp b))
    (hr : supp ((cochainComplex s.X).d b) ⊆ range (Subtype.val : s.regularStratum 0 → s.X)) :
    (s.atlas 0 (by rw [G.top]; decide)).trace
      (cochainComplex.pull (⟨Subtype.val, continuous_subtype_val⟩ : C(s.regularStratum 0, s.X)) ((cochainComplex s.X).d b)) = 0 := by
  by_contra h
  have hb : SupportedClass G s b := ⟨hp, hc, inter_subset_left.trans hr, h⟩
  -- bound codes by compactness
  obtain ⟨k, hk⟩ := hc.elim_directed_cover _ s.upper
    (fun x _ => mem_iUnion.mpr ⟨s.stratumIndex x, le_refl (s.stratumIndex x)⟩)
    (Monotone.directed_le (fun _ _ h _ hx => le_trans hx h))
  exact impossible hs hb k hk

end Yamabe.Continuation.StratumInduction.InductionData

end

end OAI
