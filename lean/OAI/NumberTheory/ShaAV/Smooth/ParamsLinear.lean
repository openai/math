module

public import OAI.NumberTheory.ShaAV.Smooth.Arc

/-!
# Parameter linear algebra
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.AV

instance params_nonempty (X : AV) : Nonempty X.Params := by
  let e : (X.tangent 0 X.den) ≃ₗ[ℂ] (Fin X.g → ℂ) := (Module.finBasis ℂ _).equivFun
  obtain ⟨g, hg⟩ := e.toLinearMap.exists_extend
  let f := g - (LinearMap.proj X.den).smulRight (g (X.coord 0))
  have hf (v : X.ι → ℂ) : f v = g v - v X.den • g (X.coord 0) := rfl
  refine ⟨⟨LinearMap.toMatrix' f, ?_, ?_⟩⟩
  · intro a
    change (LinearMap.toMatrix' f).mulVec (X.coord 0) a = 0
    rw [LinearMap.toMatrix'_mulVec, hf, X.coord_zero_den, one_smul, sub_self]
    rfl
  · intro v hv h
    have h' : (LinearMap.toMatrix' f).mulVec v = 0 := funext h
    rw [LinearMap.toMatrix'_mulVec, hf, (X.mem_tangent.mp hv).1, zero_smul, sub_zero] at h'
    have he : (⟨v, hv⟩ : X.tangent 0 X.den) = 0 := by
      apply e.injective
      rw [map_zero]
      change e.toLinearMap _ = 0
      rw [← hg]
      exact h'
    exact congrArg Subtype.val he

namespace Params

variable {X : AV} (p : X.Params)

/-- The linear map defined by the parameter matrix. -/
def lin : (X.ι → ℂ) →ₗ[ℂ] (Fin X.g → ℂ) :=
  Matrix.toLin' p.mat

lemma lin_apply (v : X.ι → ℂ) (a : Fin X.g) :
    p.lin v a = ∑ j, p.mat a j * v j := rfl

lemma reg_iff_injective {x : X} (hx : X.coord x X.den ≠ 0) :
    p.Reg x ↔ Function.Injective (p.lin.comp (X.tangent x X.den).subtype) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    exact Subtype.ext (h.2 _ v.property (congrFun hv))
  · intro h
    exact ⟨hx, fun v hv he => congrArg Subtype.val (h ⟨v,hv⟩ (funext he))⟩

lemma reg_iff_surjective {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (X.tangent x X.den) = X.g) :
    p.Reg x ↔ Function.Surjective (p.lin.comp (X.tangent x X.den).subtype) := by
  rw [p.reg_iff_injective hx,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])]

lemma reg_iff_exists {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (X.tangent x X.den) = X.g) :
    p.Reg x ↔ ∀ z, ∃ v ∈ X.tangent x X.den, p.lin v = z := by
  rw [p.reg_iff_surjective hx hdim]
  simp only [Function.Surjective, Subtype.exists, LinearMap.comp_apply, Submodule.coe_subtype, exists_prop]

end Params
end SAV.AV
