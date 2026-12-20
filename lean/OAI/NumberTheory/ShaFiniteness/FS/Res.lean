module

public import OAI.NumberTheory.ShaFiniteness.FS.Square

/-!
# Restriction of thickness
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Stage
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script}

namespace Cabinet

variable (C : Cabinet D) {s t u : C.menu}

theorem res_surjective (h : t.val.Thin s.val) : Function.Surjective (C.res s t) := by
  obtain ⟨w,hw⟩ := C.surj t
  rw [← C.res_ev h] at hw
  exact Function.Surjective.of_comp hw

@[simp] theorem res_self (s) : C.res s s = 1 := by
  obtain ⟨w,hw⟩ := C.surj s
  ext x
  obtain ⟨z,rfl⟩ := hw x
  exact DFunLike.congr_fun (C.res_ev (.refl s.val) w) z

theorem res_comp (h : u.val.Thin t.val) (k : t.val.Thin s.val) :
    (C.res t u).comp (C.res s t) = C.res s u := by
  obtain ⟨w,hw⟩ := C.surj s
  ext x
  obtain ⟨z,rfl⟩ := hw x
  rw [Obj.Hom.comp_apply, ← Obj.Hom.comp_apply (C.res s t), C.res_ev k,
    ← Obj.Hom.comp_apply, C.res_ev h, ← Obj.Hom.comp_apply, C.res_ev (h.trans k)]

theorem res_branch (h : t.val.Thin s.val) (σ X) :
    (C.res s t).map ((C.slot s).branch σ X) =
      (C.slot t).branch σ ((C.res s t).map X) := by
  unfold BAction.branch BAction.pr
  rw [← Obj.Hom.comp_map, ← Obj.Hom.comp_map, C.res_act h (D.rat_proj _)]

end Cabinet
end OAI.NumberTheory.ShaFiniteness
