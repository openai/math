module

public import OAI.Yamabe.Cohomology.CohomologyAlgebra
public import Mathlib.Topology.LocallyConstant.Basic

namespace OAI

/-! Zeroth cohomology and locally constant functions. -/

set_option autoImplicit false

public section

namespace Yamabe.Cohomology.AlexanderSpanier

variable {X : Type*} [TopologicalSpace X]

theorem cochainComplex.d_embed_eq_zero_iff (f : X → ℚ) :
    (cochainComplex X).d (cochainComplex.embed f) = 0 ↔ IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  simp_rw [← cochainComplex.notMem_supp_d_embed, notMem_supp]
  exact ⟨fun h _ => h ▸ GermEq.refl, GermEq.ext⟩

theorem H.isLocallyConstant_point (a : H X) :
    IsLocallyConstant (H.point a) := by
  rw [← cochainComplex.d_embed_eq_zero_iff]
  obtain ⟨c,hc,rfl⟩ := (cochainComplex X).cl_surjective a
  rw [H.point_cl hc, cochainComplex.embed_point, RationalComplex.d_project, hc, map_zero]

theorem H.π_zero_connected [PreconnectedSpace X] (x : X) (a : H X) :
    (cochainComplex X).π 0 a = H.point a x • 1 := by
  have h : H.point a = H.point a x • 1 := by
    ext y
    simpa using (H.isLocallyConstant_point a).apply_eq_of_preconnectedSpace y x
  rw [H.π_zero]
  exact (congrArg (fun f => (cochainComplex X).cl (cochainComplex.embed f)) h).trans (by simp)

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
