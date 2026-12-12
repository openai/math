module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleSymmetry
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Extension

/-!
# Extension via Triangulation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open scoped ContDiff

private lemma positive (e : ℂ ≃ₜ ℂ) (h : ContDiff ℝ ∞ e) (k : ContDiff ℝ ∞ e.symm)
    {a : ℝ} {z} (p : 0 < a * (fderiv ℝ e z).det) (x) : 0 < a * (fderiv ℝ e x).det := by
  have c : Continuous (fun x => a * (fderiv ℝ e x).det) :=
    continuous_const.mul (ContinuousLinearMap.continuous_det.comp (h.continuous_fderiv (by simp)))
  by_contra! hx
  obtain ⟨w,_,hw⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ z)
    c.continuousOn ⟨hx,p.le⟩
  have d := (mul_eq_zero.mp hw).resolve_left (left_ne_zero_of_mul p.ne')
  have m := fderiv_comp w ((k.differentiable (by simp)) (e w)) ((h.differentiable (by simp)) w)
  rw [show ⇑e.symm ∘ e = id from funext (e.symm_apply_apply), fderiv_id] at m
  have eq : (1 : ℝ) = (fderiv ℝ e.symm (e w)).det * (fderiv ℝ e w).det :=
    (show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id).symm.trans
      (by rw [m]; exact LinearMap.det_comp _ _)
  rw [d,mul_zero] at eq; exact one_ne_zero eq

private lemma mirror_map (x : ℂ) : star x * Complex.I ∈ patch ↔ x ∈ patch := by
  simp [mem_patch,add_comm]
  tauto

private lemma mirror_edge (j t) :
    star (edge j (1-t)) * Complex.I = edge ((Equiv.swap 0 2) j) t := by
  change Triangulation.mirror (edge _ _) = _
  have a (i : Fin 3) : Triangulation.mirror (corner i) = corner (-i) := by
    fin_cases i
    · exact map_zero Triangulation.mirror
    · change star (1:ℂ) * Complex.I = Complex.I; simp
    · change star Complex.I * Complex.I = 1; simp
  have b : (Equiv.swap 0 2) j = -(j+1) := by fin_cases j <;> decide
  rw [b, edge, map_add, map_smul, map_smul, a, a, edge, show -(j+1) + 1 = -j by fin_cases j <;> decide,
    sub_sub_cancel, add_comm]

theorem Swivel.of_prerequisites : Swivel where
  extend {z} hz _ hs _ he hz' hd := by
    obtain ⟨e,h,k,m,d⟩ := Triangulation.extend_patch hz hs he hz' hd
    split at d
    next hp =>
      refine ⟨⟨e,false,Equiv.refl _,?_,h,k,positive _ h k (z := z) ?_,fun j t _ =>
        d (edge_notMem_interior j t)⟩,m⟩
      · apply compl_injective
        rw [← image_compl_eq e.bijective]
        exact (d.mono (compl_subset_compl.mpr interior_subset)).image_eq.trans (image_id _)
      · simpa [m.fderiv_eq]
    next hp =>
      refine ⟨⟨e,true,Equiv.swap 0 2,?_,h,k,positive _ h k (z := z) ?_,fun j t _ =>
        (d (edge_notMem_interior j (1-t))).trans (mirror_edge j t)⟩,m⟩
      · apply compl_injective
        rw [← image_compl_eq e.bijective,
          (d.mono (compl_subset_compl.mpr interior_subset)).image_eq]
        exact Subset.antisymm (image_subset_iff.mpr fun x hx => (mirror_map x).not.mpr hx)
          (fun x hx => ⟨_,(mirror_map x).not.mpr hx,Triangulation.mirror_square x⟩)
      · simpa [m.fderiv_eq] using ((not_lt.mp hp).lt_of_ne hd)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
