module

public import OAI.NumberTheory.ShaAV.Projectivize.Interface
import OAI.NumberTheory.ShaAV.Projectivize.ChartProof
import OAI.NumberTheory.ShaAV.Projectivize.Construct
import OAI.NumberTheory.ShaAV.Projectivize.Operations

/-!
# Projectivization

Arbitrary abelian varieties admit classical projective models on complex
points. The coordinates are equivariant with respect to every automorphism
of the complexes over the base.
-/

namespace SAV.Projectivize

variable {k : Type} [Field k] [Algebra k ℂ]

private noncomputable def act (A : AbVar k) (σ : ℂ ≃ₐ[k] ℂ) :
    A.Point ℂ ≃+ A.Point ℂ where
  toFun := A.map σ.toAlgHom
  invFun := A.map σ.symm.toAlgHom
  left_inv x := by rw [← AbVar.map_comp, AlgEquiv.symm_comp, A.map_id]
  right_inv x := by rw [← AbVar.map_comp, AlgEquiv.comp_symm, A.map_id]
  map_add' := map_add _

public instance : HasProjectiveModel where
  exists_model A := by
    intro alg
    obtain ⟨top, B, compat⟩ := ChartBridge.exists_chart A
    obtain ⟨T⟩ := B.coordinates
    let X : AV := {
      toPV := T.pv
      irred := T.irred
      reg_add := T.reg_add
      reg_neg := T.reg_neg
    }
    exact ⟨X, .refl _, fun σ => T.equivariant (g := act A σ) (compat σ)⟩

end SAV.Projectivize
