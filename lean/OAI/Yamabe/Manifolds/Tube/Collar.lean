module

public import OAI.Yamabe.Manifolds.Orientation.Basic
public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
public import OAI.Yamabe.Manifolds.Tube.Gluing
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.ProductDifferential

namespace OAI

/-!
# Orientations on collars and glued manifolds
-/

public section

set_option maxSynthPendingDepth 8

open Function Filter Set Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {X Y E F : Type*}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {o : Orientation X} {p : Orientation Y}

namespace Tube

variable {t : Tube X Y}

theorem Oriented.orien_eq (hp : t.Oriented o p) : t.orien o = p := by
  funext y
  rw [orien, ← Orientation.PreservesOrientationOn.eqOn_pullWithin hp (t.centralSlice_domain y)]
  exact SignEquiv.symm_apply_apply ..

-- Continuity on the seam, given continuity of the pulled-back orientation.
private theorem orien_seam [RegularModel Y 1] [FiniteDimensional ℝ F]
    (hr : (o.pullWithin t.embedding t.domain).RegularOn t.domain) : (t.orien o).Regular := by
  intro y _
  have ht : Tendsto (fun z : Y => ((0 : ℝ), z)) (𝓝[univ] y) (𝓝[t.domain] (0, y)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (fun z _ => t.centralSlice_domain z)
  have hc : chartSource y ∈ 𝓝[univ] y := mem_nhdsWithin_of_mem_nhds (chartSource_mem y)
  filter_upwards [ht.eventually (hr _ (t.centralSlice_domain y)), hc] with z hz hzc
  apply (LinearOrientation.prod LinearOrientation.real).injective
  have h := (LinearOrientation.pos_id LinearOrientation.real).prodMap
    (LinearOrientation.pos_cmap (t.orien o z) (A := diff (coord y) z) (coordDiff _ hzc).bijective)
  have hd : diff (coord ((0 : ℝ), y)) (0, z) =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (diff (coord y) z) := by
    rw [← diff_coord_self (0 : ℝ)]
    exact diff_prodMap (z := ((0 : ℝ), z)) (smoothAt_coord_self _) (smoothAt_coord hzc)
  rw [← h.2, ← hd, orien, orien, SignEquiv.apply_symm_apply, SignEquiv.apply_symm_apply]
  exact hz

variable [RegularModel X ⊤] [RegularModel Y ⊤] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {s : Set X}

theorem Oriented.regular (hp : t.Oriented o p) (ht : t.RegularOn s) (ho : o.RegularOn s) :
    p.Regular := by
  rw [← hp.orien_eq]
  exact orien_seam (ho.pullWithin (ht.smoothOn.of_le le_top)
    (fun _ hz => ht.sub (t.mapsTo hz)) t.uniqueDiffOnLeaves_domain (fun z hz => (hp z hz).1))

/-- The induced orientation is automatically positive, because positivity can be
checked at the center (time continuity). -/
theorem RegularOn.pos_orien (ht : t.RegularOn s) (hs : UniqueDiffOnLeaves s)
    (ho : o.RegularOn s) :
    t.Oriented o (t.orien o) := by
  have hm : MapsTo t.embedding t.domain s := fun _ hz => ht.sub (t.mapsTo hz)
  have hb : ∀ z ∈ t.domain, Bijective (diffWithin t.embedding t.domain z) :=
    fun z hz => (((ht.localInverseWithin hz).of_le le_top).diffEquiv
      (t.uniqueDiffOnLeaves_domain.uniqueDiffWithinLeaf hz) (hs.uniqueDiffWithinLeaf (hm hz))).bijective
  have hr := ho.pullWithin (ht.smoothOn.of_le le_top) hm t.uniqueDiffOnLeaves_domain hb
  have hp := Orientation.regular_real.prod (orien_seam hr)
  rintro ⟨r, y⟩ hz
  -- The product and pulled-back orientations agree at time zero, hence at r.
  have hc : IsPreconnected t.span := by
    unfold span
    cases t.side
    · exact isPreconnected_Ioc
    · exact isPreconnected_Ico
    · exact isPreconnected_Ioo
  have he : EqOn (Orientation.real.prod (t.orien o)) (o.pullWithin t.embedding t.domain)
      (t.span ×ˢ {y}) := by
    refine hp.regularOn.eqOn (hr.mono (prod_mono Subset.rfl (subset_univ _)))
      (hc.prod isPreconnected_singleton) (x := (0, y)) ⟨t.zero_mem, rfl⟩ ?_
    exact (LinearOrientation.prod LinearOrientation.real).apply_symm_apply _
  rw [he (x := (r, y)) ⟨hz.1, rfl⟩]
  exact Orientation.preservesOrientationOn_pullWithin o hb _ hz

theorem Regular.pos_orien (ht : t.Regular) (ho : o.Regular) :
    t.Oriented o (t.orien o) :=
  RegularOn.pos_orien ht uniqueDiffOnLeaves_univ ho

theorem Regular.orien_regular (ht : t.Regular) (ho : o.Regular) : (t.orien o).Regular :=
  (ht.pos_orien ho).regular ht ho

end Tube

namespace Glue

variable {A B G H : Type*}
  [TopologicalSpace A] [Space A] [Model A G] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace B] [Space B] [Model B H] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [RegularModel A ⊤] [RegularModel B ⊤] [RegularModel X ⊤] [RegularModel Y ⊤] [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {g : Glue A B X Y} {oa : Orientation A} {ob : Orientation B}

/-- Recover orientations of pieces. -/
theorem Regular.orien_cut (hg : g.Regular) (ho : o.Regular) :
    (o.pull g.left).Regular ∧ (o.pull g.right).Regular ∧
    g.Oriented (o.pull g.left) (o.pull g.right) o (g.tube.orien o) := by
  have hf := hg.smooth_left.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have hk := hg.smooth_right.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have hl := Orientation.preservesOrientation_pull o (f := g.left) (fun a => (hg.diffEquiv_left a).bijective)
  have hr := Orientation.preservesOrientation_pull o (f := g.right) (fun b => (hg.diffEquiv_right b).bijective)
  have ht := hg.tube.pos_orien ho
  refine ⟨hl.regular ho hf, hr.regular ho hk, hl, hr, ht, ?_, ?_⟩
  · apply Orientation.PreservesOrientationOn.of_comp_left _ hl hf.smoothOn (hg.regular_leftTube.smoothOn.of_le le_top)
      g.leftTube.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ (mapsTo_univ ..)
    exact (Orientation.PreservesOrientationOn.mono ht (hg.tube.smoothOn.of_le le_top) g.tube.uniqueDiffOnLeaves_domain g.leftTube.uniqueDiffOnLeaves_domain
      (fun _ hz => (g.leftTube_dom.mp hz).1)).congr_f g.left_eq
  · apply Orientation.PreservesOrientationOn.of_comp_left _ hr hk.smoothOn (hg.regular_rightTube.smoothOn.of_le le_top)
      g.rightTube.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ (mapsTo_univ ..)
    exact (Orientation.PreservesOrientationOn.mono ht (hg.tube.smoothOn.of_le le_top) g.tube.uniqueDiffOnLeaves_domain g.rightTube.uniqueDiffOnLeaves_domain
      (fun _ hz => (g.rightTube_dom.mp hz).1)).congr_f g.right_eq

theorem Regular.orien_cut_left (hg : g.Regular) (ho : o.Regular)
    (hr : ob.PreservesOrientation o g.right) (hp : g.rightTube.Oriented ob p) :
    (o.pull g.left).Regular ∧ g.Oriented (o.pull g.left) ob o p := by
  obtain ⟨h, _, hpos⟩ := hg.orien_cut ho
  rw [← hp.orien_eq, hr.eq_pull, hpos.rightTube.orien_eq]
  exact ⟨h, hpos⟩

/-- Glue orientations across a seam if they induce the same one on the seam. -/
theorem Regular.orien_join (hg : g.Regular) (ha : oa.Regular) (hb : ob.Regular)
    (hl : g.leftTube.Oriented oa p) (hr : g.rightTube.Oriented ob p) :
    ∃ o : Orientation X, o.Regular ∧ g.Oriented oa ob o p := by
  let l a := LinearOrientation.cmap (diff g.left a) (oa a)
  let r b := LinearOrientation.cmap (diff g.right b) (ob b)
  have pl a : LinearOrientation.Pos (oa a) (l a) (diff g.left a) :=
    ⟨(hg.diffEquiv_left a).bijective, rfl⟩
  have pr b : LinearOrientation.Pos (ob b) (r b) (diff g.right b) :=
    ⟨(hg.diffEquiv_right b).bijective, rfl⟩
  -- The two orientations pushed forward agree all along the seam.
  have hm (y : Y) : l (g.leftTube.centralSlice y) = r (g.rightTube.centralSlice y) := by
    have hz := g.leftTube.centralSlice_domain y
    have hz' := g.rightTube.centralSlice_domain y
    have h := (pl _).comp (hl _ hz)
    have h' := (pr _).comp (hr _ hz')
    rw [hg.diff_left_tube hz] at h
    rw [hg.diff_right_tube hz'] at h'
    exact h.2.symm.trans h'.2
  let o : Orientation X := g.join l r
  have hla : oa.PreservesOrientation o g.left := by
    intro a _
    rw [show o (g.left a) = _ from g.join_left l r a]
    exact pl a
  have hrb : ob.PreservesOrientation o g.right := by
    intro b _
    rw [show o (g.right b) = _ from g.join_right hm b]
    exact pr b
  -- Check continuity on each closed piece.
  have h₁ := Orientation.PreservesOrientationOn.inverse hla (hg.smooth_left.smoothOn.of_le le_top) (hg.smoothOn_left.of_le le_top)
    uniqueDiffOnLeaves_univ hg.uniqueDiffOnLeaves_left (mapsTo_univ ..) (fun _ hx => g.left_leftInv hx)
  have h₂ := Orientation.PreservesOrientationOn.inverse hrb (hg.smooth_right.smoothOn.of_le le_top) (hg.smoothOn_right.of_le le_top)
    uniqueDiffOnLeaves_univ hg.uniqueDiffOnLeaves_right (mapsTo_univ ..) (fun _ hx => g.right_rightInv hx)
  have ho : o.Regular := by
    rw [Orientation.Regular, ← g.cover]
    exact (h₁.regularOn ha (hg.smoothOn_left.of_le le_top) (mapsTo_univ ..) hg.uniqueDiffOnLeaves_left).union
      (h₂.regularOn hb (hg.smoothOn_right.of_le le_top) (mapsTo_univ ..) hg.uniqueDiffOnLeaves_right)
      hg.closed_left hg.closed_right
  refine ⟨o, ho, ?_⟩
  rw [hla.eq_pull]
  exact (hg.orien_cut_left ho hrb hr).2

end Glue

end Yamabe.Manifolds

end
end OAI
