import Mathlib.Analysis.Convex.Contractible
import OAI.Topology.PlotCovers
import OAI.Topology.HermitianLine.Homotopy

/-!
We glue compatible Hermitian lines over the convex pieces of a parameter cell.
A section on one fiber extends over the cell with prescribed behavior at spatial infinity.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Topology.AffinePlot
open HermitianLine HermitianLine.Hc Set Filter Function _root_.Topology TopologicalSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s u : Set E}
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X]

omit [FiniteDimensional ℝ E] in
lemma cover_all (hs : Cell s) {g : E → Prop}
    (h : ∀ᶠ p in cover s, ∀ x ∈ p.v, g x) :
    ∀ x ∈ s, g x := by
  obtain ⟨_, _, k, eq⟩ := cover_finite hs h
  intro x hx
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp (show x ∈ _ from eq.symm ▸ hx)
  exact k _ hp _ hx

lemma cover_tail (hs : Cell s) {ι : Type*} {l : Filter ι} {g : ι → E → Prop}
    (h : ∀ᶠ p in cover s, ∀ᶠ i in l, ∀ x ∈ p.v, g i x) :
    ∀ᶠ i in l, ∀ x ∈ s, g i x := by
  apply Eventually.mono _ (fun _ => cover_all hs)
  exact cover_uniform hs (h.mono fun _ k => k.mono fun _ a _ j _ hx => a _ (j hx))

omit [FiniteDimensional ℝ E] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] in
private lemma Covered.det {good : Piece s → Prop}
    (h : Covered good u)
    {L M : Line (E × X)} {V : Set (E × X)} (hc : IsClosed V)
    (eq : ∀ p, good p → L.EqOn M ((Prod.fst ⁻¹' p.v) ∩ V)) :
    IsClosed u ∧ L.EqOn M ((Prod.fst ⁻¹' u) ∩ V) := by
  induction h with
  | one p k => exact ⟨p.cell.compact.isClosed, eq p (k _ Subset.rfl)⟩
  | empty => exact ⟨isClosed_empty, fun _ hz => hz.1.elim⟩
  | union _ _ i j =>
    rw [preimage_union, union_inter_distrib_right]
    exact ⟨i.1.union j.1, i.2.union j.2
      ((i.1.preimage continuous_fst).inter hc)
      ((j.1.preimage continuous_fst).inter hc)⟩

structure BundleAtInfinity (L : Line (E × X)) (f : E × X → Circle) (u : Set E) : Prop where
  bundle : L.LocallyTrivialOn (Prod.fst ⁻¹' u)
  tail : ∃ w : Set X, IsClosed w ∧ w ∈ cocompact X ∧ L.SectionOn f (u ×ˢ w)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [T2Space X] [SecondCountableTopology X] in
lemma BundleAtInfinity.of_tail {L : Line (E × X)} {f : E × X → Circle}
    (hb : L.LocallyTrivialOn (Prod.fst ⁻¹' u))
    (ht : ∀ᶠ x in cocompact X, ∀ e ∈ u, L.SectionWithinAt f (Prod.fst ⁻¹' u) (e, x)) :
    BundleAtInfinity L f u := by
  obtain ⟨k, hk, h⟩ := mem_cocompact.mp ht
  obtain ⟨k', hk', sub⟩ := exists_compact_superset hk
  exact ⟨hb, (interior k')ᶜ, isOpen_interior.isClosed_compl,
    mem_of_superset hk'.compl_mem_cocompact (compl_subset_compl.mpr interior_subset),
    fun _ hz => (h (compl_subset_compl.mpr sub hz.2) _ hz.1).mono fun _ => And.left⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma BundleAtInfinity.matched {L M : Line (E × X)} {f : E × X → Circle}
    (h : BundleAtInfinity L f u) (eq : L.EqOn M (Prod.fst ⁻¹' u)) :
    BundleAtInfinity M f u :=
  let ⟨w, c, t, o⟩ := h.tail
  ⟨h.bundle.matched eq, w, c, t, o.matched (eq.mono fun _ => And.left)⟩

lemma BundleAtInfinity.union {L : Line (E × X)} {f : E × X → Circle} {v : Set E}
    (h : BundleAtInfinity L f u) (k : BundleAtInfinity L f v)
    (cu : IsClosed u) (cv : IsClosed v) :
    BundleAtInfinity L f (u ∪ v) := by
  obtain ⟨_, c, t, o⟩ := h.tail
  obtain ⟨_, d, t', o'⟩ := k.tail
  refine ⟨h.bundle.union k.bundle (cu.preimage continuous_fst) (cv.preimage continuous_fst),
    _, c.inter d, inter_mem t t', ?_⟩
  rw [union_prod]
  exact (o.mono (prod_mono_right inter_subset_left)).union
    (o'.mono (prod_mono_right inter_subset_right)) (cu.prod (c.inter d)) (cv.prod (c.inter d))

lemma Covered.glue {good : Piece s → Prop}
    (h : Covered good u)
    {L : Piece s → Line (E × X)} {f : E × X → Circle}
    (hb : ∀ p, good p → BundleAtInfinity (L p) f p.v)
    (eq : ∀ p, good p → ∀ q, good q →
      (L p).EqOn (L q) (Prod.fst ⁻¹' (p.v ∩ q.v))) :
    IsClosed u ∧ ∃ N : Line (E × X),
      BundleAtInfinity N f u ∧
      ∀ p, good p → N.EqOn (L p) (Prod.fst ⁻¹' (u ∩ p.v)) := by
  induction h with
  | one p k => exact ⟨p.cell.compact.isClosed, L p, hb p (k _ Subset.rfl), eq p (k _ Subset.rfl)⟩
  | empty =>
    exact ⟨isClosed_empty, 1, ⟨Line.locallyTrivial_one.on _, univ, isClosed_univ, univ_mem,
      fun _ hz => hz.1.elim⟩, fun _ _ _ hz => hz.1.elim⟩
  | @union a b ha _ i j =>
    obtain ⟨ca, A, hA, m⟩ := i
    obtain ⟨cb, B, hB, n⟩ := j
    have e : A.EqOn B ((Prod.fst ⁻¹' a) ∩ (Prod.fst ⁻¹' b)) := by
      have hc : IsClosed ((Prod.fst ⁻¹' a) ∩ (Prod.fst ⁻¹' b) : Set (E × X)) :=
        (ca.inter cb).preimage continuous_fst
      exact (ha.det hc (fun p hp =>
        ((m p hp).mono (fun _ hz => ⟨hz.2.1, hz.1⟩)).trans
          ((n p hp).symm.mono fun _ hz => ⟨hz.2.2, hz.1⟩))).2.mono fun _ hz => ⟨hz.1, hz⟩
    obtain ⟨N, l, r⟩ := e.glue
    refine ⟨ca.union cb, N, (hA.matched l.symm).union (hB.matched r.symm) ca cb,
      fun p hp => ?_⟩
    rw [union_inter_distrib_right, preimage_union]
    exact ((l.mono (preimage_mono inter_subset_left)).trans (m p hp)).union
      ((r.mono (preimage_mono inter_subset_left)).trans (n p hp))
      ((ca.inter p.cell.compact.isClosed).preimage continuous_fst)
      ((cb.inter p.cell.compact.isClosed).preimage continuous_fst)

lemma proper_tail {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsProperMap f) : Tendsto f (cocompact A) (cocompact B) := by
  intro s hs
  obtain ⟨_, k, i⟩ := mem_cocompact.mp hs
  exact mem_cocompact.mpr ⟨_, hf.isCompact_preimage k, preimage_mono i⟩

section Space
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

/-- Section in the given line with prescribed representative near infinity. -/
def Matches (L : Line Y) (f v : Y → Circle) : Prop :=
  L.IsSection v ∧ v =ᶠ[cocompact Y] f

omit [T2Space Y] in
lemma matches_iff {L : Line Y} {f v : Y → Circle} :
    Matches L f v ↔ (L / Line.of f).IsSection (v/f) ∧ (v/f) =ᶠ[cocompact Y] 1 := by
  rw [Matches, Line.has_iff_eq, Line.has_iff_eq, map_div, div_left_inj]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · exact h.mono fun _ hx => div_eq_one.mpr hx
  · exact h.mono fun _ hx => div_eq_one.mp hx

lemma zero_matches {L : Line Y} {x : Hc Y 2} {f : Y → Circle}
    (h : IsLineClass (L / Line.of f) x) :
    x = 0 ↔ ∃ v, Matches L f v := by
  rw [h.eq_zero]
  simp only [matches_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u*f, by rwa [mul_div_cancel_right]⟩
  · rintro ⟨_, hu⟩
    exact ⟨_, hu⟩

variable [CompactSpace Y] [ContractibleSpace Y] [SecondCountableTopology Y]

lemma matched_fill {L : Line (Y × X)} {f : Y × X → Circle}
    (p : Y) (Q : (X → Circle) → Prop)
    (hb : L.LocallyTrivial) (ht : (L / Line.of f).CompactlySupported)
    (hp : (∃ v, Matches (L.pull (Prod.mk p)) (f ∘ Prod.mk p) v ∧ Q v) ∨
      (Subsingleton (Hc X 2) ∧ ∀ v, Q v)) :
    ∃ v, Matches L f v ∧ Q (v ∘ Prod.mk p) := by
  have hx := lineClass_spec _ (hb.div (Line.locallyTrivial_of f)) ht
  generalize (lineClass _ (hb.div (Line.locallyTrivial_of f)) ht) = x at hx
  have h0 : x = 0 := by
    obtain ⟨_, rfl⟩ := contractible_snd.2 x
    apply (map_eq_zero_iff _ contractible_snd.1).mpr
    rcases hp with ⟨_,h,_⟩|⟨h,_⟩
    · have h' := hx.pull (proper_slice p)
      rw [Line.pull_div (proper_slice p).continuous, Line.pull_of (proper_slice p).continuous,
          slice_snd] at h'
      exact (zero_matches h').mpr ⟨_, h⟩
    · exact h.allEq ..
  obtain ⟨v, hv⟩ := (zero_matches hx).mp h0
  rcases hp with ⟨w,hw,hq⟩|⟨_,hq⟩
  swap
  · exact ⟨v, hv, hq _⟩
  let r := w / (v ∘ Prod.mk p)
  have cr : Continuous r := hw.1.continuous (hv.1.pull (proper_slice p).continuous)
  have tr : r =ᶠ[cocompact X] 1 :=
    (hw.2.and ((proper_tail (proper_slice p)).eventually hv.2)).mono
      fun _ h => div_eq_one.mpr (h.1.trans h.2.symm)
  refine ⟨(r ∘ Prod.snd) * v, ⟨?_, ?_⟩, ?_⟩
  · rw [← one_mul L]
    exact (Line.has_one.mpr (cr.comp continuous_snd)).mul hv.1
  · filter_upwards [(proper_tail isProperMap_snd_of_compactSpace).eventually tr, hv.2]
      with z hz hz'
    change r z.2 * v z = f z
    rw [hz, hz', Pi.one_apply, one_mul]
  · exact (show ((r ∘ Prod.snd) * v) ∘ Prod.mk p = w from
      funext fun _ => div_mul_cancel ..).symm ▸ hq

end Space

lemma BundleAtInfinity.fill (hs : Cell s)
    {L : Line (E × X)} {f : E × X → Circle}
    (h : BundleAtInfinity L f s)
    (p : s) (Q : (X → Circle) → Prop)
    (hp : (∃ v, Matches (L.pull (Prod.mk p.1)) (f ∘ Prod.mk p.1) v ∧ Q v) ∨
      (Subsingleton (Hc X 2) ∧ ∀ v, Q v)) :
    ∃ v, L.SectionOn v (Prod.fst ⁻¹' s) ∧
      (∀ᶠ x in cocompact X, ∀ e ∈ s, v (e, x) = f (e, x)) ∧ Q (v ∘ Prod.mk p.1) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs.compact
  let : ContractibleSpace s := hs.convex.contractibleSpace hs.nonempty
  let j : s × X → E × X := Prod.map Subtype.val id
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.prodMap .id
  have hb : (L.pull j).LocallyTrivial :=
    h.bundle.pull hj.continuous.continuousOn (fun z _ => z.1.prop)
  have ht : (L.pull j / Line.of (f ∘ j)).CompactlySupported := by
    obtain ⟨w, _, t, o⟩ := h.tail
    obtain ⟨k, hk, kw⟩ := mem_cocompact.mp t
    refine .of_compact (isProperMap_snd_of_compactSpace.isCompact_preimage hk) ?_
    have o' := o.pull (p := j) (r := (Prod.snd ⁻¹' k)ᶜ)
      hj.continuous.continuousOn (fun z hz => ⟨z.1.prop, kw hz⟩)
    intro z hz
    rw [map_div, map_one]
    exact div_eq_one.mpr (o' z hz).symm
  obtain ⟨v, hv, q⟩ := matched_fill p Q hb ht (by
    rw [← Line.pull_comp L j (proper_slice p).continuous]
    exact hp)
  let u := extend j v 1
  have e : u ∘ j = v := funext (hj.injective.extend_apply v 1)
  rw [← e] at hv q
  refine ⟨u, ((Line.pull_has_iff hj L u).mp hv.1).mono
    (fun z hz => ⟨(⟨_, hz⟩, z.2), rfl⟩), ?_, q⟩
  obtain ⟨k, hk, hi⟩ := mem_cocompact.mp hv.2
  filter_upwards [(hk.image continuous_snd).compl_mem_cocompact] with x hx e he
  exact hi (a := (⟨e, he⟩, x)) (fun h => hx ⟨_, h, rfl⟩)

theorem patch_lines (hs : Cell s)
    {good : Piece s → Prop}
    (h : ∀ᶠ p in cover s, good p)
    {L : Piece s → Line (E × X)} {f : E × X → Circle}
    (hb : ∀ p, good p → BundleAtInfinity (L p) f p.v)
    (eq : ∀ p, good p → ∀ q, good q →
      (L p).EqOn (L q) (Prod.fst ⁻¹' (p.v ∩ q.v)))
    (a : s) (Q : (X → Circle) → Prop)
    (ha : ∀ p, good p → a.val ∈ p.v →
      (∃ v, Matches ((L p).pull (Prod.mk a.1)) (f ∘ Prod.mk a.1) v ∧ Q v) ∨
      (Subsingleton (Hc X 2) ∧ ∀ v, Q v)) :
    ∃ v, (∀ p, good p → (L p).SectionOn v (Prod.fst ⁻¹' p.v)) ∧
      (∀ᶠ x in cocompact X, ∀ e ∈ s, v (e, x) = f (e, x)) ∧ Q (v ∘ Prod.mk a.1) := by
  obtain ⟨-, N, b, m⟩ := (cover_iff.mp h hs.piece).glue hb eq
  obtain ⟨p, hp, hap⟩ : ∃ p, good p ∧ a.val ∈ p.v :=
    cover_all hs (g := fun y => ∃ p, good p ∧ y ∈ p.v)
      (h.mono fun p hp _ hy => ⟨p, hp, hy⟩) _ a.prop
  have e : N.pull (Prod.mk a.1) = (L p).pull (Prod.mk a.1) :=
    Line.eqOn_univ.mp ((m p hp).pull (proper_slice a.1).continuous.continuousOn
      (fun _ _ => ⟨a.prop, hap⟩))
  obtain ⟨v, hv, t, q⟩ := b.fill hs a Q (by rw [e]; exact ha p hp hap)
  exact ⟨v, fun p hp =>
    (hv.mono (preimage_mono p.sub)).matched ((m p hp).mono fun _ hz => ⟨p.sub hz, hz⟩),
    t, q⟩

end Topology.AffinePlot
end

end OAI
