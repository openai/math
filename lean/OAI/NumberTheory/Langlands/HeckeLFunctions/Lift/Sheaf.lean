module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.LiftExtension
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Sheaf conditions for lift coefficients
-/

public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open CategoryTheory FundamentalCurve.Sites Opposite

variable {k : Type} [CommRing k] {X : Display k}


theorem vp_isSheaf_iff (F : VP X) :
    Presheaf.IsSheaf X.J F ↔ Presieve.IsSheaf X.J (F ⋙ forget _) :=
  (Presheaf.isSheaf_iff_isSheaf_comp X.J F (forget _)).trans (isSheaf_iff_isSheaf_of_type ..)

theorem VSub.IsLocal.isSheaf {F : VP X} {S : VSub F} (h : S.IsLocal)
    (hf : Presheaf.IsSheaf X.J F) : Presheaf.IsSheaf X.J S.pre := by
  rw [vp_isSheaf_iff] at hf ⊢
  let G : Subfunctor (F ⋙ forget _) :=
    { obj Y := {x | x ∈ S.on Y.unop}
      map f _ hx := S.res f.unop hx }
  exact (G.isSheaf_iff hf).mpr fun Y x hh => h _ _ (Locally.of_sieve hh (fun _ _ => id))


theorem vpProd_isSheaf {F G : VP X} (hf : Presheaf.IsSheaf X.J F)
    (hg : Presheaf.IsSheaf X.J G) : Presheaf.IsSheaf X.J (vpProd F G) := by
  rw [vp_isSheaf_iff] at hf hg ⊢
  intro Y S hS x hx
  have ⟨a, ha, ua⟩ := hf S hS (x := fun _ f h => (x f h).1) (by
    intros _ _ _ _ _ _ _ _ _ e; exact congrArg Prod.fst (hx _ _ _ _ e))
  have ⟨b, hb, ub⟩ := hg S hS (x := fun _ f h => (x f h).2) (by
    intros _ _ _ _ _ _ _ _ _ e; exact congrArg Prod.snd (hx _ _ _ _ e))
  exact ⟨(a,b), fun _ f h => Prod.ext (ha f h) (hb f h), fun _ h =>
    Prod.ext (ua _ fun _ f h' => congrArg Prod.fst (h f h'))
      (ub _ fun _ f h' => congrArg Prod.snd (h f h'))⟩

namespace Extension

variable {P : Type} [AddCommGroup P] [Module ℝ P] (E : Extension X P)

theorem asub_local : E.asub.IsLocal := by
  intro Y x h
  exact E.mem_asub.mpr (Lifted.locality (h.mono fun _ _ hh => by
    rw [map_zero]
    exact E.mem_asub.mp hh))

theorem csub_local : E.csub.IsLocal :=
  fun _ _ h => E.mem_csub.mpr (Lifted.locality
    (h.mono fun _ _ hh => E.mem_csub.mp hh))

theorem c₀sub_local : E.c₀sub.IsLocal :=
  fun _ _ h => E.mem_c₀sub.mpr (Lifted.locality
    (h.mono fun _ _ hh => E.mem_c₀sub.mp hh))

theorem bsub_local : E.bsub.IsLocal := by
  intro Y x h
  apply E.mem_bsub.mpr
  exact h.bind fun _ _ hh => Locally.mono (E.mem_bsub.mp hh) fun _ _ hh' => by
    rw [resm_comp_apply]
    exact hh'

theorem isSheafA (hd : Presheaf.IsSheaf X.J E.D) : Presheaf.IsSheaf X.J E.A :=
  E.asub_local.isSheaf hd

theorem isSheafC₀ (ht : Presheaf.IsSheaf X.J E.T) (hd : Presheaf.IsSheaf X.J E.D) :
    Presheaf.IsSheaf X.J E.C₀ :=
  E.c₀sub_local.isSheaf (vpProd_isSheaf ht hd)

end Extension
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
