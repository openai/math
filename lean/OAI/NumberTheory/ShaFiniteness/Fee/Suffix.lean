module
public import OAI.NumberTheory.ShaFiniteness.Fee.Web
public import OAI.NumberTheory.ShaFiniteness.FS.ResFee
public import OAI.NumberTheory.ShaFiniteness.FS.Send

/-!
# Suffix prices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

open WC.Bundle

variable {D : Script}

namespace Cabinet
variable (C : Cabinet D) {s t : C.menu}

theorem good_suffix (s : C.menu) (v : Option Stamp) :
    (C.slot s).Good (C.suffix s v) := by
  rcases C.suffix_cases s v with e | ⟨t,h,e⟩ <;> rw [e]
  · exact (C.slot s).good_top
  · exact (C.res_rational h 0 0).ker

theorem suffix_self (s : C.menu) : C.suffix s (some s.val) = ⊥ := by
  rw [C.suffix_some s (.refl s.val), C.res_self]
  exact Hom.ker_eq_bot.mpr (fun _ _ h => h)

theorem suffix_anti {u : C.menu} (h : u.val.Thin t.val) (k : t.val.Thin s.val) :
    C.suffix s (some t.val) ≤ C.suffix s (some u.val) := by
  rw [C.suffix_some s k, C.suffix_some s (h.trans k), ←C.res_comp h k]
  intro x hx
  rw [Hom.mem_ker] at *
  rw [Hom.comp_apply, hx, map_zero]

theorem suffix_lb (h : t.val.Thin s.val) {w : ℝ}
    (hw : Function.Surjective (C.ev s w)) :
    -((C.slot t).can w).mass ≤ ((C.slot s).can w).price (C.suffix s (some t.val)) := by
  have b := (C.res_fee h w hw).map ⊤
  rw [top_inf_eq, Hom.map_top, Hom.range_eq_top.mpr (C.res_surjective h),
    deg_top, deg_top, ← C.suffix_some s h, ((C.good_suffix _ _).can _).price,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at b
  linarith

end Cabinet

namespace Square
variable (S : Square D) {s t : S.menu}

theorem ordinary_res_can (h : t.val.Thin s.val) (w) :
    ((S.slot s).can w).Fee ((S.slot t).can w) (S.res s t) (S.ordinary s) :=
  S.res_fee_can h (S.ev_bijective s).2 w

theorem ordinary_res_sep (h : t.val.Thin s.val) (w) :
    ((S.slot s).sep w).Fee ((S.slot t).sep w) (S.res s t) (S.ordinary s) :=
  S.res_fee_sep h (S.ev_bijective s).2 w

theorem price_suffix (h : t.val.Thin s.val) :
    -(S.ordinary t + s.val.width * t.val.nu) ≤
      ((S.slot s).can s.val.width).price (S.suffix s (some t.val)) := by
  refine le_trans (neg_le_neg ?_)
    (S.suffix_lb h (S.ev_bijective s).2)
  rw [(S.slot t).mass_width t.val.width, Plate.capacity, S.slot_vol, t.val.rate_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (sub_le_self _ t.val.width_pos.le) t.val.nu_pos.le) _

end Square

end OAI.NumberTheory.ShaFiniteness
