module

public import OAI.Yamabe.TorusCap.BoundaryFieldSliceData
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-!
Regularity of tangential derivatives on products with the three-torus.
The parameter can be just continuous (using `Param`).
-/

set_option autoImplicit false

namespace Yamabe.TorusCap

open Manifolds Set

variable {P F : Type*} [TopologicalSpace P] [Space P]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

-- jointly smooth chart addition, lifted through torus
private theorem smooth_shift :
    Smooth n (fun p : Tor3 × (Fin 3 → ℝ) => inverseCoord p.1 p.2) := by
  intro p
  have ht : Smooth n (torusQuotient : (Fin 3 → ℝ) → Tor3) :=
    smooth_pi.mpr fun i => smooth_coe_circle.comp (smooth_id.apply i)
  have hc : SmoothAt n (coord p.1) p.1 := by
    refine smoothAt_pi.mpr fun i => ?_
    have hi : SmoothAt n (coord (p.1 i)) (p.1 i) :=
      smoothWithin_coord_circle (by simp)
    exact hi.comp (f := fun x : Tor3 => x i) (smoothAt_id.apply i)
  have he :
      (fun p : Tor3 × (Fin 3 → ℝ) => inverseCoord p.1 p.2) =
        fun x => torusQuotient (x.2 + (coord p.1 x.1 + torusLog p.1)) := by
    funext x
    rw [inverseCoord_torus, coord_torus]
    simp [torusQuotient_add]
  rw [he]
  exact ht.comp_smoothAt (smoothAt_id.snd.add ((hc.comp (f := Prod.fst) smoothAt_id.fst).add smoothAt_const))

private theorem partial_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : P × E → F} {s : Set P} (hu : SmoothOn (n+1) u (s ×ˢ univ)) :
    SmoothOn n (fun p => fderiv ℝ (fun t => u (p,t)) 0) s := by
  let t : Set (P × E) := s ×ˢ univ
  have ht (p : P) : UniqueDiffOn ℝ (Prod.mk p ⁻¹' t) := by
    change UniqueDiffOn ℝ (Prod.mk p ⁻¹' s ×ˢ univ)
    by_cases hp : p ∈ s
    · rw [mk_preimage_prod_right hp]
      exact uniqueDiffOn_univ
    · rw [mk_preimage_prod_right_eq_empty hp]
      exact uniqueDiffOn_empty
  have h : SmoothOn n (fun x => fderivWithin ℝ (fun y => u (x.1,y)) (Prod.mk x.1 ⁻¹' t) x.2) t :=
    fun x hx => (hu x hx).fderivWithin_right le_rfl ht hx
  refine (h.comp (f := fun p => (p,0)) (smoothOn_id.prodMk smoothOn_const)
    (fun _ hp => ⟨hp, mem_univ _⟩)).congr ?_
  intro x hx
  simp [t, mk_preimage_prod_right hx]

/-- Differentiating on torus slices in a smooth family. -/
public theorem smoothOn_sliceDerivative {u : P × Tor3 → F} {s : Set P}
    (hu : SmoothOn (n+1) u (s ×ˢ univ)) (i : Fin 3) :
    SmoothOn n (fun p => sliceDerivative i (fun y => u (p.1,y)) p.2) (s ×ˢ univ) := by
  have h : SmoothOn (n+1) (fun x : (P × Tor3) × (Fin 3 → ℝ) =>
      u (x.1.1, inverseCoord x.1.2 x.2)) ((s ×ˢ univ) ×ˢ univ) :=
    hu.comp (smoothOn_id.fst.fst.prodMk (smooth_shift.comp_smoothOn
      (smoothOn_id.fst.snd.prodMk smoothOn_id.snd))) (fun _ hx => ⟨hx.1.1, mem_univ _⟩)
  refine ((partial_zero h).clm_apply (g := fun _ => Hexagonal.e i) smoothOn_const).congr ?_
  intro x _
  unfold sliceDerivative diff diffWithin
  have hx : coord x.2 x.2 = 0 := by simp [coord_torus]
  have hs : leafTargetOn x.2 univ ∈ nhds 0 := by
    have e : leafTargetOn x.2 univ = leafTarget x.2 := by simp [leafTargetOn, leafTarget]
    rw [e, leafTarget_torus]
    exact Metric.ball_mem_nhds _ (by norm_num)
  rw [hx, fderivWithin_of_mem_nhds hs]
  rfl

public theorem smooth_sliceDerivative {u : Tor3 → F} (hu : Smooth (n+1) u) (i : Fin 3) :
    Smooth n (sliceDerivative i u) := by
  have h : SmoothOn n (fun p : ℝ × Tor3 => sliceDerivative i u p.2) (univ ×ˢ univ) :=
    smoothOn_sliceDerivative (hu.comp_smoothOn smoothOn_id.snd) i
  rw [univ_prod_univ, smoothOn_univ] at h
  exact h.comp (f := fun x => (0,x)) (smooth_const.prodMk smooth_id)

end Yamabe.TorusCap

end OAI
