module

public import OAI.NumberTheory.ShaAV.Statement.Restrict
import OAI.NumberTheory.ShaAV.Place.Extension

/-! # Restriction of Sha -/

public section

set_option autoImplicit false

namespace SAV.AbVar

variable {k K L : Type} [Field k] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra k K] [Algebra k L]

lemma res_mem_Sha (A : AbVar k) (f : Lift k K L) {x} (hx : x ∈ A.Sha K) :
    A.res f x ∈ A.Sha L := by
  rw [mem_Sha_iff] at hx ⊢
  intro v
  obtain ⟨w, g, hg⟩ := exists_place_map f.base v
  have h : ((v.lift k).comp f).base = ((Lift.of g).comp (w.lift k)).base :=
    AlgHom.ext fun x => (hg x).symm
  rw [← A.res_comp, A.res_eq _ _ h, A.res_comp, hx, map_zero]

end SAV.AbVar
