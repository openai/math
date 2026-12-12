import Mathlib.Analysis.Normed.Module.Connected
import OAI.Topology.OpenCell
import OAI.Topology.PuncturedSphere

/-!
A compact connected second-countable Hausdorff four-manifold is homeomorphic to the four-sphere if a
chart in its punctured complement covers the boundary sphere of a coordinate ball about the
puncture.
-/

open Topology

namespace OAI.Topology.OpenCell

open Set Filter Metric
open PuncturedSphere

theorem sphere_iff_punctured_engulfing {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] (x : X) :
    Nonempty (X ≃ₜ Sphere₄) ↔
      ∀ K : Set (puncture x), IsCompact K → ∃ f : EuclideanSpace ℝ (Fin 4) → puncture x,
        IsOpenEmbedding f ∧ K ⊆ range f := by
  rw [homeomorphic_iff_puncture x]
  constructor
  · rintro ⟨F⟩ K _
    exact ⟨F.symm, F.symm.isOpenEmbedding, F.symm.surjective.range_eq ▸ subset_univ _⟩
  · intro h
    let : LocallyCompactSpace (puncture x) := (isOpen_compl_singleton (x := x)).locallyCompactSpace
    exact nonempty_homeomorph_of_engulfing h

end OAI.Topology.OpenCell

namespace OAI.Topology.OpenCell

section
open Set Filter Metric Function TopologicalSpace

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isConnected_compl_closedBall (p : 1 < Module.rank ℝ E) (r : ℝ) (z : 0 ≤ r) :
    IsConnected ((closedBall (0 : E) r)ᶜ) := by
  let f : ℝ × E → E := fun x => x.1 • x.2
  let S : Set (ℝ × E) := Ioi r ×ˢ sphere (0 : E) 1
  have W : IsConnected S := isConnected_Ioi.prod (isConnected_sphere p _ zero_le_one)
  rw [show (closedBall (0 : E) r)ᶜ = f '' S from ?_]; exact W.image f (by fun_prop)
  ext x
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  constructor
  · intro a
    have H := lt_of_le_of_lt z a
    refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨a, ?_⟩, ?_⟩
    · change ‖x‖⁻¹ • x ∈ sphere (0 : E) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg H.le,
        inv_mul_cancel₀ H.ne']
    dsimp only [f]
    rw [smul_smul, mul_inv_cancel₀ H.ne', one_smul]
  rintro ⟨⟨u, y⟩, ⟨hu, h⟩, rfl⟩
  change r < u at hu
  change y ∈ sphere (0 : E) 1 at h
  dsimp only [f]
  rw [norm_smul, Real.norm_of_nonneg (z.trans hu.le), mem_sphere_zero_iff_norm.mp h, mul_one]
  exact hu

end

open Set Filter Metric Function TopologicalSpace

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [PreconnectedSpace X] [ProperSpace E]
  {f : E → X}

omit [NormedSpace ℝ E] [CompactSpace X] in
private lemma image_compl_closedBall_inter_nonempty (hf : IsOpenEmbedding f) {C D U V : Set X}
    (hc : IsClosed C) (hu : IsOpen U) (m : (range f)ᶜ = C ∪ D)
    (inside : C ⊆ U) (out : D ⊆ V) (sep : Disjoint U V) (ne : C.Nonempty) (r : ℝ) :
    ((f '' (closedBall 0 r)ᶜ) ∩ U).Nonempty := by
  classical
  by_contra q
  let I := closedBall (0 : E) r
  have hi : IsCompact (f '' I) := (isCompact_closedBall ..).image hf.continuous
  have equals : C = U ∩ (f '' I)ᶜ := by
    ext x
    constructor
    · intro h
      constructor
      · exact inside h
      have hp : x ∈ (range f)ᶜ := m.symm ▸ mem_union_left D h
      exact fun z => hp (image_subset_range _ _ z)
    rintro ⟨s, t⟩
    have y : x ∈ (range f)ᶜ := by
      rintro ⟨w, rfl⟩
      exact q ⟨f w, ⟨w, fun h => t ⟨w, h, rfl⟩, rfl⟩, s⟩
    exact (show x ∈ C ∪ D from m ▸ y).resolve_right fun h => disjoint_left.mp sep s (out h)
  have cu : C = univ := IsClopen.eq_univ ⟨hc, equals ▸ (hu.inter hi.isClosed.isOpen_compl)⟩ ne
  exact (show f 0 ∈ (range f)ᶜ from by rw [m, cu]; exact Or.inl (mem_univ _)) (mem_range_self _)

theorem isPreconnected_compl_range (p : 1 < Module.rank ℝ E) (hf : IsOpenEmbedding f) :
    IsPreconnected ((range f)ᶜ) := by
  apply isPreconnected_closed_iff.mpr
  intro U V u v m ne ge
  classical
  let C := (range f)ᶜ ∩ U
  let D := (range f)ᶜ ∩ V
  by_contra q
  have hc : IsClosed C := hf.isOpen_range.isClosed_compl.inter u
  have hd : IsClosed D := hf.isOpen_range.isClosed_compl.inter v
  obtain ⟨W, Z, w, z, i, o, d⟩ := normal_separation hc hd
    (disjoint_left.mpr fun x h k => q ⟨x, h.1, h.2, k.2⟩)
  have cut : (range f)ᶜ = C ∪ D := by
    refine le_antisymm (fun x h => ?_) (union_subset inter_subset_left inter_subset_left)
    rcases m h with h'|h'; exacts [Or.inl ⟨h,h'⟩, Or.inr ⟨h,h'⟩]
  let B := f ⁻¹' (W ∪ Z)ᶜ
  have wall : (W ∪ Z)ᶜ ⊆ range f := by
    intro x h
    by_contra g
    exact h (union_subset_union i o (cut ▸ g))
  have hB : IsCompact B := by
    apply hf.isEmbedding.isCompact_iff.mpr
    rw [show f '' B = _ from image_preimage_eq_of_subset wall]
    exact (w.union z).isClosed_compl.isCompact
  obtain ⟨r, L⟩ := hB.isBounded.subset_closedBall 0
  let I := closedBall (0 : E) (max r 0)
  let S := f '' Iᶜ
  have Sconn : IsConnected S :=
    (isConnected_compl_closedBall p _ (le_max_right r 0)).image f hf.continuous.continuousOn
  have sub : S ⊆ W ∪ Z := by
    rintro x ⟨y, t, rfl⟩
    by_contra k
    exact t (closedBall_subset_closedBall (le_max_left r 0) (L (show y ∈ B from k)))
  obtain ⟨x, _, hW, hZ⟩ := Sconn.2 W Z w z sub
    (image_compl_closedBall_inter_nonempty hf hc w cut i o d ne (max r 0))
    (image_compl_closedBall_inter_nonempty hf hd z (cut.trans (union_comm ..)) o i d.symm ge (max r 0))
  exact disjoint_left.mp d hW hZ

end OAI.Topology.OpenCell

/-! ## One-core simplification of puncture recognition -/

namespace OAI.Topology.OpenCell

noncomputable section

open Set Function Metric PuncturedSphere
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- One open cell `f` away from the puncture `e 0`, provided it covers the outside of `e`, is
enough. -/
theorem engulfing_of_compl_subset_chart {e : E → X} (he : IsOpenEmbedding e)
    (f : E → puncture (e 0)) (hf : IsOpenEmbedding f)
    (covers : (range e)ᶜ ⊆ range (Subtype.val ∘ f)) :
    ∀ K : Set (puncture (e 0)), IsCompact K → ∃ g : E → puncture (e 0),
      IsOpenEmbedding g ∧ K ⊆ range g := by
  let Y := puncture (e 0)
  let i : Y → X := Subtype.val
  have hi : IsOpenEmbedding i := (isOpen_compl_singleton (x := e 0)).isOpenEmbedding_subtypeVal
  intro K hK
  let L := (range (i ∘ f))ᶜ
  have hL : IsCompact L := (hi.comp hf).isOpen_range.isClosed_compl.isCompact
  have hp : e 0 ∉ i '' K := by
    rintro ⟨x, _, r⟩
    exact x.property r
  obtain ⟨r, hr, hrK⟩ :=
    Metric.isOpen_iff.mp (((hK.image hi.continuous).isClosed.isOpen_compl).preimage he.continuous)
    0 (show e 0 ∉ i '' K from hp)
  obtain ⟨b, hb, br⟩ := exists_between hr
  obtain ⟨a, ha, ab⟩ := exists_between hb
  obtain ⟨H, hHL, hHfix, _⟩ := chart_compress he hL
    (fun x hx => by by_contra hn; exact hx (covers hn)) ha ab
  have hH0 : H (e 0) = e 0 := hHfix (mem_image_of_mem _ (mem_closedBall_self ha.le))
  let H' : Y ≃ₜ Y := H.subtype (fun z => by
    change z ∉ {e 0} ↔ H z ∉ {e 0}
    change z ≠ e 0 ↔ H z ≠ e 0
    constructor
    · exact fun ne hn => ne (H.injective (hn.trans hH0.symm))
    · rintro ne rfl
      exact ne hH0
    )
  refine ⟨H' ∘ f, H'.isOpenEmbedding.comp hf, ?_⟩
  intro x hx
  let y : Y := H'.symm x
  by_contra hn
  have hy : i y ∈ L := by
    rintro ⟨z, hz⟩
    apply hn
    change i (f z) = i y at hz
    exact ⟨z, by rw [comp_apply, hi.injective hz]; exact H'.apply_symm_apply x⟩
  obtain ⟨u, hu, h⟩ := hHL hy
  have : H (i y) = i x := congrArg i (H'.apply_symm_apply x)
  exact hrK (closedBall_subset_ball br hu) ⟨x, hx, (h.trans this).symm⟩

/-- For any chosen chart centered at any point in a compact Hausdorff second countable space,
homeomorphic to `S⁴` iff a *single* additional open 4-cell missing that point suffices for a
cover. -/
theorem sphere_iff_compl_subset_chart [SecondCountableTopology X]
    {e : EuclideanSpace ℝ (Fin 4) → X} (he : IsOpenEmbedding e) :
    Nonempty (X ≃ₜ Sphere₄) ↔
      ∃ f : EuclideanSpace ℝ (Fin 4) → puncture (e 0),
        IsOpenEmbedding f ∧ (range e)ᶜ ⊆ range (Subtype.val ∘ f) := by
  constructor
  · intro h
    obtain ⟨F⟩ := (homeomorphic_iff_puncture _).1 h
    refine ⟨F.symm, F.symm.isOpenEmbedding, fun x hx => ?_⟩
    have hx' : x ∈ puncture (e 0) := by
      rintro (_ : x ∈ {e 0})
      exact hx ⟨0, by aesop⟩
    refine ⟨F ⟨x, hx'⟩, ?_⟩
    simp
  · rintro ⟨f, hf, h⟩
    exact (sphere_iff_punctured_engulfing _).2 (engulfing_of_compl_subset_chart he f hf h)

end

end OAI.Topology.OpenCell

/-! ## Sphere recognition via placement of a single standard codimension-one wall -/

namespace OAI.Topology.OpenCell

open Set Filter Metric Function TopologicalSpace
open PuncturedSphere
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]

theorem compl_image_ball_subset_chart (p : 1 < Module.rank ℝ E)
    {e : E → X} (he : IsOpenEmbedding e) (r : ℝ) (z : 0 < r)
    {f : E → puncture (e 0)} (hf : IsOpenEmbedding f)
    (walls : e '' sphere 0 r ⊆ range (Subtype.val ∘ f)) :
    (e '' ball 0 r)ᶜ ⊆ range (Subtype.val ∘ f) := by
  let i : puncture (e 0) → X := Subtype.val
  have hi : IsOpenEmbedding i := (isOpen_compl_singleton (x := e 0)).isOpenEmbedding_subtypeVal
  let L := (range (i ∘ f))ᶜ
  let C := e '' closedBall 0 r
  let U := e '' ball 0 r
  have l : IsPreconnected L := isPreconnected_compl_range p (hi.comp hf)
  have BL : L ⊆ U ∪ Cᶜ := by
    classical
    intro x hx
    by_cases h : x ∈ C
    · left
      obtain ⟨t, p, rfl⟩ := h
      refine ⟨t, mem_ball.mpr ?_, rfl⟩
      have d : dist t 0 ≠ r := fun g => hx (walls ⟨t, g, rfl⟩)
      exact lt_of_le_of_ne (mem_closedBall.mp p) d
    right; exact h
  have sub : U ⊆ C := image_mono ball_subset_closedBall
  have inside : L ⊆ U := by
    apply (l.subset_or_subset (he.isOpenMap _ isOpen_ball)
      ((isCompact_closedBall ..).image he.continuous).isClosed.isOpen_compl
      sub.disjoint_compl_right BL).resolve_right
    intro out
    have x : e 0 ∈ L := by rintro ⟨w,hw⟩; exact (f w).property hw
    exact out x (sub ⟨0, mem_ball_self z, rfl⟩)
  intro x hx
  by_contra q
  exact hx (inside q)

theorem sphere_iff_image_sphere_subset_chart [SecondCountableTopology X]
    {e : EuclideanSpace ℝ (Fin 4) → X} (he : IsOpenEmbedding e)
    (r : ℝ) (z : 0 < r) :
    Nonempty (X ≃ₜ Sphere₄) ↔
      ∃ f : EuclideanSpace ℝ (Fin 4) → puncture (e 0),
        IsOpenEmbedding f ∧ e '' sphere 0 r ⊆ range (Subtype.val ∘ f) := by
  constructor
  · intro h
    obtain ⟨F⟩ := (homeomorphic_iff_puncture _).1 h
    refine ⟨F.symm, F.symm.isOpenEmbedding, fun x hx => ?_⟩
    have hx' : x ∈ puncture (e 0) := by
      rintro g
      obtain ⟨w, h, rfl⟩ := hx
      have eq : w = 0 := he.injective g
      rw [eq, mem_sphere, dist_self] at h
      exact z.ne h
    refine ⟨F ⟨x, hx'⟩, ?_⟩
    simp
  · rintro ⟨f, hf, h⟩
    rw [sphere_iff_compl_subset_chart he]
    exact ⟨f, hf, Subset.trans (compl_subset_compl.mpr (image_subset_range e _))
      (compl_image_ball_subset_chart
        (Module.one_lt_rank_of_one_lt_finrank
          (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) by simp))
        he r z hf h)⟩

end OAI.Topology.OpenCell
