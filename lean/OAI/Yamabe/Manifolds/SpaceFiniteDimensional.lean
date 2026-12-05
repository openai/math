module

public import OAI.Yamabe.Manifolds.Smooth.LinearMaps
public import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-!
# Finite-dimensional smoothness tests

We work with finite bases in normed spaces over ℝ; in the operator-valued
case only the source must be finite-dimensional.
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {X : Type*} [TopologicalSpace X] [Space X]
variable {n : ℕ∞} {s : Set X} {x : X}

variable [FiniteDimensional ℝ E] {f : X → E} {a : X → E →L[ℝ] F}

theorem smoothWithin_iff_dual :
    SmoothWithin n f s x ↔ ∀ ξ : E →L[ℝ] ℝ, SmoothWithin n (fun y => ξ (f y)) s x := by
  refine ⟨fun h ξ => h.clm ξ, fun h => ?_⟩
  let b := Module.finBasis ℝ E
  have e : f = fun y => ∑ i, b.repr (f y) i • b i := funext fun y => (b.sum_repr (f y)).symm
  rw [e]
  exact SmoothWithin.sum (fun i _ => (h ((b.coord i).toContinuousLinearMap)).smul smoothWithin_const)

theorem smoothWithin_clm_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    SmoothWithin n a s x ↔ ∀ i, SmoothWithin n (fun y => a y (b i)) s x := by
  refine ⟨fun h _ => h.clm_apply smoothWithin_const, fun h => ?_⟩
  let T (i : ι) : F →L[ℝ] E →L[ℝ] F :=
    ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap
  have e : a = fun y => ∑ i, T i (a y (b i)) := by
    ext y v
    rw [sum_apply]
    change a y v = ∑ i, b.repr v i • a y (b i)
    simp_rw [← map_smul, ← map_sum, b.sum_repr]
  rw [e]
  exact SmoothWithin.sum (fun i _ => (h i).clm (T i))

theorem smoothWithin_clm_iff :
    SmoothWithin n a s x ↔ ∀ v, SmoothWithin n (fun y => a y v) s x :=
  ⟨fun h _ => h.clm_apply smoothWithin_const,
    fun h => (smoothWithin_clm_basis (Module.finBasis ℝ E)).mpr (fun _ => h _)⟩

theorem smoothAt_iff_dual : SmoothAt n f x ↔ ∀ ξ : E →L[ℝ] ℝ, SmoothAt n (fun y => ξ (f y)) x :=
  smoothWithin_iff_dual

theorem smoothAt_clm_iff : SmoothAt n a x ↔ ∀ v, SmoothAt n (fun y => a y v) x :=
  smoothWithin_clm_iff

theorem smoothOn_iff_dual : SmoothOn n f s ↔ ∀ ξ : E →L[ℝ] ℝ, SmoothOn n (fun y => ξ (f y)) s :=
  ⟨fun h ξ => h.clm ξ, fun h y hy => smoothWithin_iff_dual.mpr (fun ξ => h ξ y hy)⟩

theorem smoothOn_clm_iff : SmoothOn n a s ↔ ∀ v, SmoothOn n (fun y => a y v) s :=
  ⟨fun h _ => h.clm_apply smoothOn_const, fun h y hy => smoothWithin_clm_iff.mpr (fun v => h v y hy)⟩

theorem smooth_iff_dual : Smooth n f ↔ ∀ ξ : E →L[ℝ] ℝ, Smooth n (fun y => ξ (f y)) :=
  ⟨fun h ξ => h.clm ξ, fun h y => smoothAt_iff_dual.mpr (fun ξ => h ξ y)⟩

theorem smooth_clm_iff : Smooth n a ↔ ∀ v, Smooth n (fun y => a y v) :=
  ⟨fun h _ => h.clm_apply smooth_const, fun h y => smoothAt_clm_iff.mpr (fun v => h v y)⟩

end Yamabe.Manifolds

end

end

end OAI
