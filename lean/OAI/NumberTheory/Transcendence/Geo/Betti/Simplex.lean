module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fin.VecNotation

/-! # Finite barycentric coordinates

The semialgebraic and singular models use simplices as subspaces of finite
products of real lines, with coordinates that sum to one.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

/-- The simplex in the Euclidean coordinates indexed by a finite set. -/
def barycentricSimplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

namespace BarycentricSimplex
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

instance : FunLike (barycentricSimplex X) X ℝ where
  coe w := w.val
  coe_injective := fun _ _ h => Subtype.ext h

@[simp] lemma coordinate_nonneg (w : barycentricSimplex X) (i : X) : 0 ≤ w i :=
  w.property.1 i

@[simp] lemma coordinate_sum (w : barycentricSimplex X) : ∑ i, w i = 1 :=
  w.property.2

lemma le_one (w : barycentricSimplex X) (i : X) : w i ≤ 1 := by
  classical
  calc
    w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => coordinate_nonneg w j) (Finset.mem_univ i)
    _ = 1 := coordinate_sum w

/-- The vertex at the given index. -/
def vertex [DecidableEq X] (i : X) : barycentricSimplex X :=
  ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by simp⟩

@[simp] lemma vertex_val [DecidableEq X] (i : X) : (vertex i).val = Pi.single i 1 := rfl

@[simp] lemma vertex_apply [DecidableEq X] (i j : X) :
    vertex i j = if j = i then 1 else 0 := Pi.single_apply _ _ _

lemma convex (X : Type*) [Fintype X] : Convex ℝ (barycentricSimplex X) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  change ∑ i, (a * x i + b * y i) = 1
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, mul_one] using hab

instance : CompactSpace (barycentricSimplex X) := by
  apply isCompact_iff_compactSpace.mp
  have description : barycentricSimplex X =
      (⋂ i : X, {w : X → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
    ext w
    simp [barycentricSimplex]
  have closed : IsClosed (barycentricSimplex X) := by
    rw [description]
    exact (isClosed_iInter fun i : X => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop : Continuous (fun w : X → ℝ => ∑ i, w i)) continuous_const)
  have cube : IsCompact (Set.Icc (0 : X → ℝ) 1) := isCompact_Icc
  refine cube.of_isClosed_subset closed (fun w hw => ?_)
  exact ⟨hw.1, fun i => le_one ⟨w, hw⟩ i⟩

instance [Nonempty X] : PathConnectedSpace (barycentricSimplex X) := by
  classical
  exact isPathConnected_iff_pathConnectedSpace.mp
    (Convex.isPathConnected (convex X) ⟨_, (vertex (Classical.arbitrary X)).property⟩)

instance [Subsingleton X] : Subsingleton (barycentricSimplex X) where
  allEq x y := by
    apply Subtype.ext
    funext i
    classical
    have weight (w : barycentricSimplex X) : w i = 1 :=
      (Fintype.sum_eq_single i (fun j h => (h (Subsingleton.elim j i)).elim)).symm.trans
        (coordinate_sum w)
    exact (weight x).trans (weight y).symm

/-- Add together the coordinates whose indices have the same image. -/
noncomputable def map (f : X → Y) (x : barycentricSimplex X) : barycentricSimplex Y :=
  ⟨FunOnFinite.linearMap ℝ ℝ f x.val, by
    classical
    refine ⟨fun j => ?_, ?_⟩
    · rw [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_nonneg (fun i _ => coordinate_nonneg x i)
    · simpa only [FunOnFinite.linearMap_apply_apply] using
        (Finset.sum_fiberwise Finset.univ f x.val).trans (coordinate_sum x)⟩

lemma continuous_map (f : X → Y) : Continuous (map f) :=
  ((FunOnFinite.continuous_linearMap ℝ ℝ f).comp
    continuous_subtype_val).subtype_mk _

@[simp] lemma map_id_apply (x : barycentricSimplex X) : map id x = x :=
  Subtype.ext (by simp [map])

lemma map_comp_apply (f : X → Y) (g : Y → Z) (x : barycentricSimplex X) :
    map g (map f x) = map (g ∘ f) x :=
  Subtype.ext (by simp [map, FunOnFinite.linearMap_comp])

@[simp] lemma map_vertex [DecidableEq X] [DecidableEq Y] (f : X → Y) (i : X) :
    map f (vertex i) = vertex (f i) :=
  Subtype.ext (by simp [map, vertex])

/-- The simplex point with all coordinates equal. -/
noncomputable def barycenter [Nonempty X] : barycentricSimplex X :=
  ⟨fun _ => (Fintype.card X : ℝ)⁻¹, by
    refine ⟨fun _ => by positivity, ?_⟩
    simp⟩

@[simp] lemma barycenter_apply [Nonempty X] (i : X) :
    (barycenter : barycentricSimplex X) i = (Fintype.card X : ℝ)⁻¹ := rfl

lemma intervalWeights_mem (t : unitInterval) :
    ![1 - (t : ℝ), (t : ℝ)] ∈ barycentricSimplex (Fin 2) := by
  refine ⟨Fin.forall_fin_two.mpr ⟨sub_nonneg.mpr t.property.2, t.property.1⟩, ?_⟩
  simp [Fin.sum_univ_two]

/-- Identify a two-coordinate probability vector with its second coordinate. -/
noncomputable def interval : barycentricSimplex (Fin 2) ≃ₜ unitInterval where
  toFun x := ⟨x 1, coordinate_nonneg x 1, le_one x 1⟩
  invFun t := ⟨_, intervalWeights_mem t⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have h := coordinate_sum x
    rw [Fin.sum_univ_two] at h
    fin_cases i
    · change 1 - x 1 = x 0
      linarith
    · rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk _ intervalWeights_mem
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val

end BarycentricSimplex
end OAI.NumberTheory.Transcendence
