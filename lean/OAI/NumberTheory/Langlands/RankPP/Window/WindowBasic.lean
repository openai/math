module

public import OAI.NumberTheory.Langlands.CostWindow
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.ObsBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankPP.Window

variable {C : Ac} {R : Type} [Ring R] [PartialOrder R] {S : RankPP C R}
  (W : S.Window) {X : C} (p q : S.pred X)

@[simp] theorem gap_self : W.gap p p = 0 := W.dst.len.gap_self _

theorem gap_add_bonus : W.gap p q + W.bonus p q = W.scale * S.len.gap p q := by
  unfold gap bonus RawPP.Length.gap
  rw [sub_add_sub_cancel, mul_sub, W.len, W.len]

theorem bonus_sup :
    W.bonus p q = W.dst.len (W.sp (p ⊔ q)) - W.dst.len (W.sp p ⊔ W.sp q) := by
  unfold bonus
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_comm, W.dst.len.sup_add_inf, W.len, W.len, W.len, W.len,
    ← mul_add, ← mul_add, S.len.sup_add_inf]

theorem bonus_comm : W.bonus p q = W.bonus q p := by
  unfold bonus
  rw [inf_comm, inf_comm p]

section
variable [IsOrderedAddMonoid R]

theorem gap_nonneg : 0 ≤ W.gap p q :=
  W.dst.mono.gap_nonneg _ _

theorem gap_eq_zero : W.gap p q = 0 ↔ W.sp p ≤ W.sp q :=
  W.dst.strict.gap_eq_zero

theorem gap_triangle (r : S.pred X) : W.gap p r ≤ W.gap p q + W.gap q r :=
  W.dst.mono.gap_triangle _ _ _

theorem bonus_nonneg : 0 ≤ W.bonus p q :=
  sub_nonneg.mpr (W.dst.mono (W.sp_inf_le p q))

theorem gap_mono {p p' : S.pred X} (h : p ≤ p') : W.gap p q ≤ W.gap p' q :=
  W.dst.mono.gap_mono _ (W.mono h)

theorem gap_anti {q q' : S.pred X} (h : q ≤ q') : W.gap p q' ≤ W.gap p q :=
  W.dst.mono.gap_antitone _ (W.mono h)

theorem gap_le_scale : W.gap p q ≤ W.scale * S.len.gap p q :=
  W.toObs.gap_le _ _

theorem bonus_le_scale : W.bonus p q ≤ W.scale * S.len.gap p q := by
  rw [← W.gap_add_bonus]
  exact le_add_of_nonneg_left (W.gap_nonneg p q)

end

theorem bonus_zero_iff_inf :
    W.bonus p q = 0 ↔ W.sp (p ⊓ q) = W.sp p ⊓ W.sp q := by
  rw [bonus, sub_eq_zero]
  exact ⟨fun h => W.dst.strict.eq_of_le (W.sp_inf_le p q) h.le,
    fun h => by rw [h]⟩

theorem bonus_zero_iff_sup :
    W.bonus p q = 0 ↔ W.sp (p ⊔ q) = W.sp p ⊔ W.sp q := by
  rw [bonus_sup, sub_eq_zero]
  exact ⟨fun h => (W.dst.strict.eq_of_le (W.le_sp_sup p q) h.le).symm,
    fun h => by rw [h]⟩

end OAI.NumberTheory.Langlands.RankPP.Window
