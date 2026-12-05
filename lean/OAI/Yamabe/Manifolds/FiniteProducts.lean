module
public import OAI.Yamabe.Manifolds.ProductModel
import Mathlib.Analysis.Calculus.TangentCone.Pi

namespace OAI

/-! # Finite products of manifolds -/

public section
open Set Filter Topology
namespace Yamabe.Manifolds

variable {ι : Type*} [Fintype ι] {Y F : ι → Type*} [∀ i, TopologicalSpace (Y i)]
  [∀ i, Space (Y i)] [∀ i, Model (Y i) (F i)]
  {p q : ∀ i, Y i}

lemma coord_pi (p : ∀ i, Y i) : coord p = Pi.map (fun i => coord (p i)) := rfl

lemma chartSource_pi (p : ∀ i, Y i) : chartSource p = Set.pi univ (fun i => chartSource (p i)) := by
  ext q; rw [mem_univ_pi]; exact funext_iff

omit [∀ i, Model (Y i) (F i)] in
lemma leafSet_pi (p : ∀ i, Y i) : leafSet p = Set.pi univ (fun i => leafSet (p i)) := by
  ext q; rw [mem_univ_pi]; exact funext_iff

lemma coord_leafImage_pi (p q : ∀ i, Y i) :
    coord p '' (chartSource p ∩ leafSet q) =
      Set.pi univ (fun i => coord (p i) '' (chartSource (p i) ∩ leafSet (q i))) := by
  rw [coord_pi, chartSource_pi, leafSet_pi, ← pi_inter_distrib, piMap_image_univ_pi]

lemma leafTarget_pi (p : ∀ i, Y i) :
    leafTarget p = Set.pi univ (fun i => leafTarget (p i)) := coord_leafImage_pi p p

lemma leafTargetOn_pi (p : ∀ i, Y i) (t : ∀ i, Set (Y i)) :
    leafTargetOn p (Set.pi univ t) = Set.pi univ (fun i => leafTargetOn (p i) (t i)) := by
  rw [leafTargetOn, coord_pi, chartSource_pi, leafSet_pi, ← pi_inter_distrib, ← pi_inter_distrib,
    piMap_image_univ_pi]; rfl

lemma mem_chartSource_pi : q ∈ chartSource p ↔ ∀ i, q i ∈ chartSource (p i) := by
  rw [chartSource_pi, mem_univ_pi]

variable [∀ i, NormedAddCommGroup (F i)]

lemma inside_pi : Inside p ↔ ∀ i, Inside (p i) := by
  simp_rw [Inside, ← mem_interior_iff_mem_nhds]
  rw [leafTarget_pi, interior_pi_set (finite_univ), mem_univ_pi]
  rfl

instance Boundaryless.pi [∀ i, Boundaryless (Y i)] : Boundaryless (∀ i, Y i) :=
  ⟨fun _ => inside_pi.mpr fun _ => inside _⟩

variable [∀ i, NormedSpace ℝ (F i)] {t : ∀ i, Set (Y i)}

lemma UniqueDiffWithinLeaf.pi (h : ∀ i, UniqueDiffWithinLeaf (t i) (p i)) : UniqueDiffWithinLeaf
    (Set.pi univ t) p := by
  rw [UniqueDiffWithinLeaf, leafTargetOn_pi]
  exact UniqueDiffWithinAt.univ_pi h

lemma UniqueDiffOnLeaves.pi (h : ∀ i, UniqueDiffOnLeaves (t i)) : UniqueDiffOnLeaves
    (Set.pi univ t) :=
  fun _ hp => .pi fun i => (h i).uniqueDiffWithinLeaf (mem_univ_pi.mp hp i)

instance RegularModel.pi {n : ℕ∞} [∀ i, RegularModel (Y i) n] : RegularModel (∀ i, Y i) n where
  mem p := mem_chartSource_pi.mpr fun _ => RegularModel.mem n _
  isOpen p := by
    rw [chartSource_pi]
    exact isOpen_set_pi finite_univ fun _ _ => RegularModel.isOpen n _
  leftInv p q h :=
    funext fun i => RegularModel.leftInv n (p i) (mem_chartSource_pi.mp h i)
  smoothOn_coord p q h := by
    refine SmoothWithin.pi (fun i => ?_)
    exact (smoothAt_coord (mem_chartSource_pi.mp h i)).comp_smoothWithin (smooth_apply i).smoothWithin
  smoothOn_chartInverse p w hw := by
    refine SmoothWithin.pi (fun i => ?_)
    exact smoothOn_back_projected p (fun q => q i) (fun _ h => mem_chartSource_pi.mp h i)
      (continuous_apply i) (e := fun z => z i) (by exact smooth_apply i)
      (fun _ => rfl) (fun _ => rfl) w hw
  uniqueDiff p q := by
    rw [coord_leafImage_pi]
    exact UniqueDiffOn.univ_pi fun i => RegularModel.uniqueDiff n _ _
  denseInterior p q := by
    rw [coord_leafImage_pi, interior_pi_set finite_univ, closure_pi_set]
    exact pi_mono fun _ _ => RegularModel.denseInterior n _ _

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X 1] [∀ i, RegularModel (Y i) 1]
  {f : ∀ i, X → Y i} {g : X → ∀ i, Y i} {x : X} {s : Set X}

lemma diffWithin_pi (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : ∀ i, SmoothWithin 1 (f i) s x) :
    diffWithin (fun x i => f i x) s x = .pi (fun i => diffWithin (f i) s x) :=
  diffWithin_eq (hs.uniqueDiffWithinLeaf hx)
    ((hasFDerivWithinAt_pi
      (φ := fun i => coord (f i x) ∘ f i ∘ inverseCoord x)).mpr
        fun i => (hf i).hasFDerivWithinAt_inChart)

lemma diff_pi (hf : ∀ i, SmoothAt 1 (f i) x) :
    diff (fun x i => f i x) x = .pi (fun i => diff (f i) x) :=
  diffWithin_pi (mem_univ _) uniqueDiffOnLeaves_univ hf

lemma diffWithin_pi_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : SmoothWithin 1 g s x)
    (i : ι) :
    diffWithin (fun x => g x i) s x =
      (ContinuousLinearMap.proj i).comp (diffWithin g s x) := by
  have e : diffWithin g s x = .pi (fun i => diffWithin (fun x => g x i) s x) :=
    diffWithin_pi hx hs (fun i => hg.apply i)
  rw [e]
  rfl

lemma diff_pi_apply (hg : SmoothAt 1 g x) (i : ι) :
    diff (fun x => g x i) x = (ContinuousLinearMap.proj i).comp (diff g x) :=
  diffWithin_pi_apply (mem_univ _) uniqueDiffOnLeaves_univ hg i

lemma diffWithin_proj {s : Set (∀ i, Y i)} (hp : p ∈ s) (hs : UniqueDiffOnLeaves s) (i : ι) :
    diffWithin (fun p => p i) s p = .proj i := by
  have h := diffWithin_pi_apply hp hs smoothWithin_id i
  rw [diffWithin_id hp hs] at h
  exact h

lemma diff_proj (p : ∀ i, Y i) (i : ι) : diff (fun p => p i) p = .proj i :=
  diffWithin_proj (mem_univ _) uniqueDiffOnLeaves_univ i

end Yamabe.Manifolds

end

end OAI
