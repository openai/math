module
import OAI.NumberTheory.ShaFiniteness.FS.Send
public import OAI.NumberTheory.ShaFiniteness.Fee.Value

/-!
# Nonnegativity of square fees
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits NSA

set_option synthInstance.maxSize 4096

open WC.Bundle

namespace Cabinet
variable {D : Script} (C : Cabinet D)

theorem deg_le_mass (s) (w) (h : Function.Surjective (C.ev s w)) (X) :
    ((C.slot s).can w).deg X ≤ ↑((C.slot s).can w).mass := by
  have h₁ := (C.ev_integral s w).rebate ⊤ X ∅ 0 (by simp)
  rw [Finset.sum_empty, WithBot.coe_zero, add_zero, add_zero,
    (C.neutral w).top, zero_add, Hom.map_top, Hom.range_eq_top.mpr h, top_sup_eq,
    deg_top] at h₁
  exact h₁.trans (add_le_of_nonpos_left ((C.neutral w).le _))

theorem deg_shrunk_le (s p w X) :
    (C.shrunk s p w).deg X ≤ ((C.slot s).can w).deg X := by
  have i := ((C.slot s).can w).integral_shrink _ (C.shrink_fin s p) (C.shrink_le s p)
  exact (i.map_inj (fun _ _ h => h) X).trans_eq
    (congrArg ((C.slot s).can w).deg (Hom.id_map X))

theorem ordinary_lb (s : C.menu) {c : ℝ}
    (h : ∀ X, ((C.slot s).can s.val.width).deg X ≤ ↑(C.ordinary s + c)) :
    -c ≤ C.ordinary s := by
  rw [neg_le_iff_add_nonneg, ← WithBot.coe_le_coe]
  simpa using h ⊥

theorem extra_lb (s : C.menu) (p) {c : ℝ}
    (h : ∀ X, ((C.slot s).can s.val.width).deg X ≤ ↑(C.ordinary s + c)) :
    -c ≤ C.extra s p := by
  rw [extra, le_sub_comm, sub_neg_eq_add, price]
  have hle := (C.deg_shrunk_le s p _ (C.probe s p)).trans (h _)
  revert hle
  cases (C.shrunk s p s.val.width).deg (C.probe s p) with
  | bot => intro; exact neg_le_iff_add_nonneg.mp (C.ordinary_lb s h)
  | coe _ => exact WithBot.coe_le_coe.mp

end Cabinet

namespace Square

variable {D : Script} (S : Square D)

theorem deg_le_ordinary (s : S.menu) (X) :
    ((S.slot s).can s.val.width).deg X ≤ ↑(S.ordinary s) :=
  S.deg_le_mass s _ (S.ev_bijective s).2 X

theorem ordinary_nonneg (s) : 0 ≤ S.ordinary s := by
  simpa using S.deg_le_ordinary s ⊥

theorem extra_nonneg (s p) : 0 ≤ S.extra s p := by
  rw [← neg_zero]
  exact S.extra_lb s p (by simpa using S.deg_le_ordinary s)

theorem fee_nonneg (f) : 0 ≤ S.fee f :=
  S.all_fee (P := (0 ≤ ·)) le_rfl S.ordinary_nonneg S.extra_nonneg f

end Square

end OAI.NumberTheory.ShaFiniteness
