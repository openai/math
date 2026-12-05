module

public import OAI.Yamabe.Manifolds.Tube.Basic
public import OAI.Yamabe.Manifolds.AtlasLocalDifferential
public import OAI.Yamabe.Manifolds.Thickness
import Mathlib.Analysis.Calculus.TangentCone.Real

namespace OAI

/-! Tangent maps of tubes and inclusion maps of gluings. -/

@[expose] public section

noncomputable section
open Set Filter Topology
namespace Yamabe.Manifolds

variable {A B X Y E F V : Type*}

lemma Side.uniqueDiffOnLeaves (s : Side) (r : ℝ) : UniqueDiffOnLeaves (s.span r) := by
  rw [uniqueDiffOnLeaves_selfModel]
  cases s
  · exact uniqueDiffOn_Ioc _ _
  · exact uniqueDiffOn_Ico _ _
  · exact isOpen_Ioo.uniqueDiffOn

lemma Tube.uniqueDiffOnLeaves_span (t : Tube X Y) : UniqueDiffOnLeaves t.span :=
    t.side.uniqueDiffOnLeaves t.width

variable [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Tube.uniqueDiffOnLeaves_domain [RegularModel Y 0] (t : Tube X Y) :
    UniqueDiffOnLeaves t.domain := t.uniqueDiffOnLeaves_span.prod uniqueDiffOnLeaves_univ

variable [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X 1] [RegularModel Y 1]
  {t : Tube X Y}

lemma Tube.RegularOn.diff_centralSlice {s} (h : t.RegularOn s) (y) :
    diff t.centralSlice y = (diffWithin t.embedding t.domain (0,y)).comp (.inr ℝ ℝ F) :=
  diffWithin_right (mem_univ _) uniqueDiffOnLeaves_univ t.zero_mem ((h.smoothOn _ (t.centralSlice_domain _)).of_le le_top)

namespace Tube.Regular

variable (h : t.Regular)
include h

/-- Tangent map of the tube. -/
def diffEquiv {z} (hz : z ∈ t.domain) : (ℝ × F) ≃L[ℝ] E :=
  ((h.localInverseWithin hz).of_le le_top).diffEquiv (t.uniqueDiffOnLeaves_domain.uniqueDiffWithinLeaf hz) (uniqueDiffWithinLeaf_of_mem univ_mem)

lemma coe_diffEquiv {z} (hz : z ∈ t.domain) :
    (h.diffEquiv hz).toContinuousLinearMap = diffWithin t.embedding t.domain z := rfl

lemma coe_diffEquiv_symm {z} (hz : z ∈ t.domain) :
    (h.diffEquiv hz).symm.toContinuousLinearMap = diff t.inv (t z) := rfl

lemma invertible {z} (hz : z ∈ t.domain) : (diffWithin t.embedding t.domain z).IsInvertible :=
  ⟨h.diffEquiv hz,rfl⟩

lemma invertible_inv {x} (hx : x ∈ t.range) : (diff t.inv x).IsInvertible := by
  rcases hx with ⟨z,hz,rfl⟩
  exact ⟨(h.diffEquiv hz).symm,rfl⟩

lemma diff_centralSlice_injective (y) : Function.Injective (diff t.centralSlice y) := by
  rw [h.diff_centralSlice]
  intro a b h'
  have : ((0:ℝ),a) = (0,b) := (h.diffEquiv (t.centralSlice_domain y)).injective h'
  exact congrArg Prod.snd this

end Tube.Regular

namespace Glue.Regular

variable [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
  {g : Glue A B X Y} (h : g.Regular)
include h F

section

lemma uniqueDiffOnLeaves_left : UniqueDiffOnLeaves (range g.left) := by
  rintro _ ⟨a,rfl⟩
  by_cases ha : a ∈ g.leftTube.seam
  · rcases ha with ⟨y,rfl⟩
    rw [g.left_mid]
    have h' := (h.localDiffeomorphismAt_tube (g.tube.centralSlice_domain y)).of_le (show (1:ℕ∞) ≤ ⊤ from le_top)
    exact h'.smoothAt.uniqueDiffWithinLeaf_target (g.leftTube.uniqueDiffOnLeaves_domain.uniqueDiffWithinLeaf (g.leftTube.centralSlice_domain y)) h'.diff_bijective.2
      (eventually_mem_nhdsWithin.mono fun _ hz => ⟨_,g.left_emb hz⟩)
  · exact uniqueDiffWithinLeaf_of_mem (h.nhds_left ha)

variable [Model A V] [NormedAddCommGroup V] [NormedSpace ℝ V] [RegularModel A 1]

/-- Tangent map of the left inclusion. -/
def diffEquiv_left (a : A) : V ≃L[ℝ] E :=
  ((h.localInverseWithin_left a).of_le le_top).diffEquiv (uniqueDiffWithinLeaf_of_mem univ_mem)
    (h.uniqueDiffOnLeaves_left.uniqueDiffWithinLeaf (mem_range_self a))

lemma coe_diffEquiv_left (a) :
    (h.diffEquiv_left a).toContinuousLinearMap = diff g.left a := rfl

lemma coe_diffEquiv_left_symm (a) :
    (h.diffEquiv_left a).symm.toContinuousLinearMap =
      diffWithin g.leftInv (range g.left) (g.left a) := rfl

lemma invertible_left (a) : (diff g.left a).IsInvertible := ⟨h.diffEquiv_left a,rfl⟩

lemma diff_left_tube {z} (hz : z ∈ g.leftTube.domain) :
    (diff g.left (g.leftTube z)).comp (diffWithin g.leftTube.embedding g.leftTube.domain z) = diff g.tube.embedding z := by
  rw [← diffWithin_comp_smoothAt hz g.leftTube.uniqueDiffOnLeaves_domain ((h.smooth_left _).of_le le_top)
    ((h.regular_leftTube.smoothOn _ hz).of_le le_top), diffWithin_congr_on hz g.left_eq]
  exact diffWithin_eq_diff hz g.leftTube.uniqueDiffOnLeaves_domain
    ((h.localDiffeomorphismAt_tube (g.leftTube_dom.mp hz).1).smoothAt.of_le le_top)

end

section

lemma uniqueDiffOnLeaves_right : UniqueDiffOnLeaves (range g.right) := by
  rintro _ ⟨b,rfl⟩
  by_cases hb : b ∈ g.rightTube.seam
  · rcases hb with ⟨y,rfl⟩
    rw [g.right_mid]
    have h' := (h.localDiffeomorphismAt_tube (g.tube.centralSlice_domain y)).of_le (show (1:ℕ∞) ≤ ⊤ from le_top)
    exact h'.smoothAt.uniqueDiffWithinLeaf_target (g.rightTube.uniqueDiffOnLeaves_domain.uniqueDiffWithinLeaf (g.rightTube.centralSlice_domain y)) h'.diff_bijective.2
      (eventually_mem_nhdsWithin.mono fun _ hz => ⟨_,g.right_emb hz⟩)
  · exact uniqueDiffWithinLeaf_of_mem (h.nhds_right hb)

variable [Model B V] [NormedAddCommGroup V] [NormedSpace ℝ V] [RegularModel B 1]

/-- Tangent map of the right inclusion. -/
def diffEquiv_right (b : B) : V ≃L[ℝ] E :=
  ((h.localInverseWithin_right b).of_le le_top).diffEquiv (uniqueDiffWithinLeaf_of_mem univ_mem)
    (h.uniqueDiffOnLeaves_right.uniqueDiffWithinLeaf (mem_range_self b))

lemma coe_diffEquiv_right (b) :
    (h.diffEquiv_right b).toContinuousLinearMap = diff g.right b := rfl

lemma coe_diffEquiv_right_symm (b) :
    (h.diffEquiv_right b).symm.toContinuousLinearMap =
      diffWithin g.rightInv (range g.right) (g.right b) := rfl

lemma invertible_right (b) : (diff g.right b).IsInvertible := ⟨h.diffEquiv_right b,rfl⟩

lemma diff_right_tube {z} (hz : z ∈ g.rightTube.domain) :
    (diff g.right (g.rightTube z)).comp (diffWithin g.rightTube.embedding g.rightTube.domain z) = diff g.tube.embedding z := by
  rw [← diffWithin_comp_smoothAt hz g.rightTube.uniqueDiffOnLeaves_domain ((h.smooth_right _).of_le le_top)
    ((h.regular_rightTube.smoothOn _ hz).of_le le_top), diffWithin_congr_on hz g.right_eq]
  exact diffWithin_eq_diff hz g.rightTube.uniqueDiffOnLeaves_domain
    ((h.localDiffeomorphismAt_tube (g.rightTube_dom.mp hz).1).smoothAt.of_le le_top)

end

end Glue.Regular
end Yamabe.Manifolds

end

end

end OAI
