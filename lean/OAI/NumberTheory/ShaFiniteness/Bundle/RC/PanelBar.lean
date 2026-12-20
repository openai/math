module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Panels
public import OAI.NumberTheory.RankCircuits.HX.BarExact

/-!
# Panels of free bars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Panels
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ}
variable {I : Type} (P : Panels H I)
variable {X : H.Obj} {U : X.Sub}

theorem sup_ker (i) (U : X.Sub) :
    (P.proj i X).image U ⊔ U ⊓ (P.proj i X).ker = U := by
  apply le_antisymm (sup_le (P.image_le ..) inf_le_left)
  intro _ x hx
  exact Sub.mem_sup.mpr ⟨_,(P.proj i X).mem_image_of_mem hx,x - P.proj i X x,
    Sub.mem_inf.mpr ⟨U.sub_mem hx (P.proj_mem i hx),
      Hom.mem_ker.mpr (by rw [Hom.apply_sub,P.idem_apply,sub_self])⟩,by abel⟩

theorem inf_ker (i) (U : X.Sub) :
    (P.proj i X).image U ⊓ (U ⊓ (P.proj i X).ker) = ⊥ := by
  apply bot_unique
  intro _ x hx
  rw [Sub.mem_inf,mem_image,Sub.mem_inf,Hom.mem_ker] at hx
  exact Sub.mem_bot.mpr (hx.1.2.symm.trans hx.2.2)

theorem image_inf_eq (i) (U V : X.Sub) :
    (P.proj i X).image U ⊓ (P.proj i X).image V = (P.proj i X).image U ⊓ V := by
  ext
  simp only [Sub.mem_inf,mem_image]
  tauto

theorem leak_image (i) (U V : X.Sub) :
    ((P.proj i X).image U).leak ((P.proj i X).image V) = ((P.proj i X).image U).leak V := by
  rw [Sub.leak, Sub.leak, image_inf_eq]

variable [H.Rolls] {B m n : G.R}

theorem free_image (i) (h : U.Free B m) (d : ((P.proj i X).image U).dim = B*n) :
    ((P.proj i X).image U).Free B n :=
  Sub.free_of_summand (k:=m) (by rw [P.sup_ker]; exact h) (P.inf_ker i U) d

end OAI.NumberTheory.ShaFiniteness.Panels
