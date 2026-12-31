module

public import OAI.NumberTheory.Langlands.RankPP.Window.ExactOn.WindowExact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Height.Pays

open scoped ENNReal

variable {C : Ac} {S : RankPP C ℝ} {h : S.Height}
  {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ι → S.Window}
  {X : C}

theorem mono (H : h.Pays w W) {v} (hv : v ≤ w) : h.Pays v W :=
  fun p q => (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i)
      ((W i).bonus_nonneg p q)))).trans (H p q)

theorem single (H : h.Pays w W) (hw : ∀ i, 0 ≤ w i) (i)
    (p q : S.pred X) :
    h (p ⊔ q) + h (p ⊓ q) + ENNReal.ofReal (w i * (W i).bonus p q) ≤ h p + h q :=
  (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (Finset.single_le_sum
      (f := fun i => w i * (W i).bonus p q)
      (fun i _ => mul_nonneg (hw i) ((W i).bonus_nonneg p q))
      (Finset.mem_univ i)))).trans (H p q)


theorem bonus_zero_of_le (H : h.Pays w W) (hw : ∀ i, 0 ≤ w i) {i}
    (hi : 0 < w i) {p q : S.pred X}
    (hf : h p + h q ≠ ∞) (hl : h p + h q ≤ h (p ⊔ q) + h (p ⊓ q)) :
    (W i).bonus p q = 0 := by
  suffices hb : ENNReal.ofReal (w i * (W i).bonus p q) ≤ 0 by
    refine le_antisymm ?_ ((W i).bonus_nonneg _ _)
    by_contra! hp
    exact (ENNReal.ofReal_pos.mpr (mul_pos hi hp)).not_ge hb
  rw [← ENNReal.add_le_add_iff_left hf, add_zero]
  exact (add_le_add hl le_rfl).trans (H.single hw i p q)

theorem bonus_zero (H : h.Pays w W) (hw : ∀ i, 0 ≤ w i) {i}
    (hi : 0 < w i) {p q : S.pred X}
    (hp : h p = 0) (hq : h q = 0) :
    (W i).bonus p q = 0 :=
  H.bonus_zero_of_le hw hi (by simp [hp,hq]) (by simp [hp,hq])

theorem exactOn (H : h.Pays w W) (hw : ∀ i, 0 ≤ w i) {i}
    (hi : 0 < w i) {T : PP C} (f : T.Hom S)
    (hf : ∀ {X} (p : T.pred X), h (f p) = 0) :
    (W i).ExactOn f :=
  fun p q => H.bonus_zero hw hi (hf p) (hf q)

end OAI.NumberTheory.Langlands.RawPP.Height.Pays
