module

public import OAI.Yamabe.Manifolds.Tube.Differential
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Manifolds.HalfSpace

namespace OAI

/-! Tubes, boundary and interior. -/

public section

open Set Filter Topology
namespace Yamabe.Manifolds

variable {A B X Y E F V W : Type*}

instance Side.reg (s : Side) (r : ℝ) (n : ℕ∞) : RegularModel (s.span r) n := by
  cases s <;> unfold Side.span <;> infer_instance

instance Side.half (s : Side) (r : ℝ) (n : ℕ∞) : HasBoundaryCharts (s.span r) n := by
  cases s <;> unfold Side.span <;> infer_instance

instance Tube.reg_span (t : Tube X Y) (n : ℕ∞) : RegularModel t.span n := t.side.reg _ n
instance Tube.half_span (t : Tube X Y) (n : ℕ∞) : HasBoundaryCharts t.span n := t.side.half _ n

lemma Side.span_nontrivial (s : Side) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ s.span r, z ≠ 0 := by
  obtain ⟨z,hz,h⟩ := exists_between hr
  cases s
  · exact ⟨-z,⟨neg_lt_neg h,neg_nonpos.mpr hz.le⟩,neg_ne_zero.mpr hz.ne'⟩
  · exact ⟨z,⟨hz.le,h⟩,hz.ne'⟩
  · exact ⟨z,⟨(neg_lt_zero.mpr hr).trans hz,h⟩,hz.ne'⟩

variable [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] {t : Tube X Y}

lemma Tube.Covers.shrink (h : t.Covers) {r : ℝ} (hr : 0 < r) (le : r ≤ t.width) :
    (t.shrink hr le).Covers := h

lemma Tube.Covers.inside (h : t.Covers) {x} (hx : x ∉ t.seam) : Inside x :=
  (h x).resolve_right hx

variable [NormedSpace ℝ E] [TopologicalSpace Y] [Space Y]

namespace Tube.Regular

variable [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F] (h : t.Regular)
include h F

lemma halfAt [RegularModel X 1] [RegularModel Y ⊤] [Unparameterized Y] {z} (hz : z ∈ t.domain)
    (hy : Inside z.2) :
    BoundaryChartAt ⊤ (t z) := by
  refine ((h.localInverseWithin hz).halfWithin_iff' (h.diffEquiv hz)).mp ?_
  exact (halfAt_subtype.mp (HasBoundaryCharts.halfAt ⊤ (⟨z.1,hz.1⟩ : t.span))).prod_inside
    (insideWithin_univ.mpr hy)

variable [CompleteSpace E] [CompleteSpace F]

section
variable [RegularModel X 1] [RegularModel Y 1]

lemma inside_iff {z} (hz : z ∈ t.domain) :
    Inside (t z) ↔ (t.side = .both ∨ z.1 ≠ 0) ∧ Inside z.2 := by
  have k := (h.localInverseWithin hz).of_le (show (1:ℕ∞) ≤ ⊤ from le_top)
  have hi : InsideWithin univ (t z) ↔ InsideWithin t.domain z :=
    ⟨fun hi => k.eq ▸ k.inv_smoothWithin.insideWithin_target hi (h.diffEquiv hz).symm.surjective k.inv_maps,
     fun hi => k.smoothWithin.insideWithin_target hi (h.diffEquiv hz).surjective k.maps⟩
  rw [← insideWithin_univ, hi, Tube.domain, insideWithin_prod, insideWithin_selfModel,
    ← mem_interior_iff_mem_nhds, Tube.span, t.side.mem_interior hz.1, insideWithin_univ]

lemma inside_centralSlice (y) : Inside (t.centralSlice y) ↔ t.side = .both ∧ Inside y := by
  simpa [Tube.centralSlice] using h.inside_iff (t.centralSlice_domain y)

lemma not_inside (hs : t.side ≠ .both) {x} (hx : x ∈ t.seam) : ¬ Inside x := by
  rcases hx with ⟨y,rfl⟩
  exact fun hi => hs ((h.inside_centralSlice y).mp hi).1

lemma full_y (hc : t.Covers) : Boundaryless Y := by
  constructor; intro y
  obtain ⟨r,hr,hne⟩ := t.side.span_nontrivial t.width_pos
  have hz : (r,y) ∈ t.domain := Tube.mem_domain.mpr hr
  exact ((h.inside_iff hz).mp (hc.inside ((t.embedding_mem_seam hz).not.mpr hne))).2

lemma full (hc : t.Covers) (hs : t.side = .both) : Boundaryless X := by
  have := h.full_y hc
  constructor; intro x
  rcases hc x with hi|⟨y,rfl⟩
  · exact hi
  · exact (h.inside_centralSlice y).mpr ⟨hs,Boundaryless.inside y⟩

end

lemma half [RegularModel X ⊤] [RegularModel Y ⊤] [Unparameterized X] [Unparameterized Y]
    (hc : t.Covers) : HasBoundaryCharts X ⊤ := by
  have := h.full_y hc
  apply half_iff.mpr
  intro x
  rcases hc x with hi|⟨y,rfl⟩
  · exact hi.halfAt
  · exact h.halfAt (t.centralSlice_domain y) (Boundaryless.inside y)

end Tube.Regular

namespace Glue.Regular

variable [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
  [RegularModel X 1] [CompleteSpace E] {g : Glue A B X Y} (h : g.Regular)
include h E

section
variable [Model A V] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [RegularModel A 1]

lemma inside_left {a} (ha : a ∉ g.leftTube.seam) : Inside (g.left a) ↔ Inside a :=
  have k := (h.localInverseAt_left ha).of_le (show (1:ℕ∞) ≤ ⊤ from le_top)
  ⟨fun hi => k.eq ▸ k.inv_smoothAt.inside hi k.symm.localDiffeomorphismAt.diff_bijective.2,
    fun hi => k.smoothAt.inside hi k.localDiffeomorphismAt.diff_bijective.2⟩

lemma covers_left [Boundaryless X] : g.leftTube.Covers :=
  fun _ => or_iff_not_imp_right.mpr fun ha => (h.inside_left ha).mp (Boundaryless.inside _)
end

section
variable [Model B V] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [RegularModel B 1]

lemma inside_right {b} (hb : b ∉ g.rightTube.seam) : Inside (g.right b) ↔ Inside b :=
  have k := (h.localInverseAt_right hb).of_le (show (1:ℕ∞) ≤ ⊤ from le_top)
  ⟨fun hi => k.eq ▸ k.inv_smoothAt.inside hi k.symm.localDiffeomorphismAt.diff_bijective.2,
    fun hi => k.smoothAt.inside hi k.localDiffeomorphismAt.diff_bijective.2⟩

lemma covers_right [Boundaryless X] : g.rightTube.Covers :=
  fun _ => or_iff_not_imp_right.mpr fun hb => (h.inside_right hb).mp (Boundaryless.inside _)
end

variable [Model A V] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [RegularModel A 1]
  [Model B W] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [RegularModel B 1]
  [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [RegularModel Y 1]
include F

lemma full (hl : g.leftTube.Covers) (hr : g.rightTube.Covers) : Boundaryless X := by
  have := h.regular_leftTube.full_y hl
  exact ⟨g.induction Inside
    (fun _ ha => (h.inside_left ha).mpr (hl.inside ha))
    (fun _ hb => (h.inside_right hb).mpr (hr.inside hb))
    (fun y => (h.tube.inside_centralSlice y).mpr ⟨g.tube_side,Boundaryless.inside y⟩)⟩

end Glue.Regular
end Yamabe.Manifolds

end

end OAI
