module

public import OAI.NumberTheory.Langlands.MotionArc.ArcProperties

/-!
# Comparison of arcs over the same closure homomorphism
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace MotionArc

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  (a b : MotionArc K ι ι')

omit [NumberField E] in
theorem ratio_gal (h : a.f = b.f) (e : a.f.base = b.f.base) :
    KF.gal K ι (a.ratio b e) = 1 := by
  apply ClosureHom.auto_injective
  apply b.f.comp_left_cancel
  rw [a.ratio_auto, h, ClosureHom.auto_one, ClosureHom.comp_id]

theorem inner_of_f (h : a.f = b.f) :
    ∃ z, ZF.gal K ι' z = 1 ∧ ∀ x, b.map (z * x * z⁻¹) = a.map x := by
  have e : b.f.base = a.f.base := by rw [h]
  have hg : ZF.gal K ι (1, b.ratio a e) = 1 := b.ratio_gal a h.symm e
  obtain ⟨z, hz⟩ := (b.mem_range_map (1, b.ratio a e)).mpr ⟨1,(map_one _).trans hg.symm⟩
  refine ⟨z,?_,fun x => ?_⟩
  · apply b.f.injective_galMap b.f.finite
    rw [← b.gal_map, hz, hg, map_one]
  · rw [map_mul, map_mul, map_inv, hz, b.ratio_map]
