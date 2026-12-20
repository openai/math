module
public import OAI.NumberTheory.ShaFiniteness.FS.Res
public import OAI.NumberTheory.ShaFiniteness.FS.Width

/-!
# Restriction price
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

open WC.Bundle
variable {D : Script} (C : Cabinet D) {s t : C.menu}

theorem res_fee (h : t.val.Thin s.val) (w : ℝ)
    (hw : Function.Surjective (C.ev s w)) :
    ((C.slot s).can w).Fee ((C.slot t).can w) (C.res s t)
      ((C.slot s).can w).mass := by
  have a := Integral.prod (C.ev_integral s w) (C.ev_integral t w)
  have d := a.map ⊤
  have e : ((C.ev s w).prod (C.ev t w)).range = (C.res s t).graph := by
    ext ⟨x,y⟩
    rw [Hom.mem_range]
    change _ ↔ C.res s t x = y
    rw [←C.res_ev h]
    constructor
    · rintro ⟨z,e⟩; cases e; rfl
    · rintro rfl
      obtain ⟨z,rfl⟩ := hw x
      exact ⟨z,rfl⟩
  rw [(C.neutral w).top, Hom.map_top, e] at d
  rw [WC.Bundle.Fee, deg_top]
  exact le_add_of_nonneg_left (d.trans (add_le_of_nonpos_left ((C.neutral w).le _)))

theorem res_rational (h : t.val.Thin s.val) (w w' : ℝ) :
    ((C.slot s).can w).Rational ((C.slot t).can w') (C.res s t) := by
  obtain ⟨x,hx⟩ := C.surj s
  exact (((C.slot t).fee_id x w').rational.comp (C.res_fee h x hx).rational).comp
    ((C.slot s).fee_id w x).rational

theorem spec_res (h : t.val.Thin s.val) (w w') (u) :
    ((C.slot s).can w).Spec ((C.slot t).can w') (C.res s t) u (C.rhot s t u) :=
  ⟨C.rsync h w w' u, C.rhot_base h u⟩

theorem inter_res (h : t.val.Thin s.val) :
    (C.slot s).Inter (C.slot t).toBoard (C.res s t) :=
  fun _ _ => C.res_act h (D.rat_lift (D.rat_pow ..))

theorem res_fee_can (h : t.val.Thin s.val) {x : ℝ} (hx : Function.Surjective (C.ev s x)) (w) :
    ((C.slot s).can w).Fee ((C.slot t).can w) (C.res s t)
      ((C.slot s).can x).mass := by
  rw [←add_sub_cancel x w] -- x + (w-x)
  exact (C.slot s).fee_shift _ (C.inter_res h) (C.res_fee h x hx)
    (fun _ => ⟨_, C.spec_res h _ _ _⟩) _

theorem spec_res_sep (h : t.val.Thin s.val) (w w') (u) :
    ((C.slot s).sep w).Spec ((C.slot t).sep w') (C.res s t) u (C.rhot s t u) :=
  (C.spec_res h w w' u).modify _ _ _ _ (C.rhot_enf h u)

theorem res_fee_sep (h : t.val.Thin s.val) {x : ℝ} (hx : Function.Surjective (C.ev s x)) (w) :
    ((C.slot s).sep w).Fee ((C.slot t).sep w) (C.res s t)
      ((C.slot s).can x).mass :=
  (C.res_fee_can h hx w).modify _ _ _ _
    (fun u => ⟨_, C.spec_res h w w u, C.rhot_enf h u⟩)

end OAI.NumberTheory.ShaFiniteness.Cabinet
