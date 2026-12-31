module

public import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Exactness on pulling back a filled target
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric

open scoped Ac

variable {C : Ac} (S : RankPP C) {X Y : C}

@[expose] def Filled (f : Mor X Y) (q : S.pred Y) : Prop :=
  S.map f ⊤ ⊔ q = ⊤

namespace Filled

variable {S} {f : Mor X Y} {q a b : S.pred Y} (h : Filled S f q)
include h

theorem map_pre (ha : q ≤ a) : S.map f (S.pre f a) ⊔ q = a := by
  rw [S.map_pre, inf_comm, inf_sup_assoc_of_le _ ha, h, inf_top_eq]

theorem pre_sup (ha : q ≤ a) (hb : q ≤ b) :
    S.pre f (a ⊔ b) = S.pre f a ⊔ S.pre f b := by
  have e : a ⊔ b = a ⊔ S.map f (S.pre f b) := by
    conv_lhs => rhs; rw [← h.map_pre hb, sup_comm]
    rw [← sup_assoc, sup_eq_left.mpr ha]
  rw [e, S.pre_sup_map]

theorem gap_pre (ha : q ≤ a) (hb : q ≤ b) : gap (S.pre f a) (S.pre f b) = gap a b := by
  apply le_antisymm (S.gap_pre f a b)
  refine le_trans ?_ (S.gap_map f _ _)
  have g := gap_sup_add_gap_inf (S.map f (S.pre f a)) q (S.map f (S.pre f b)) q
  rw [h.map_pre ha, h.map_pre hb, gap_self, add_zero] at g
  exact (le_add_of_nonneg_right (gap_nonneg ..)).trans g

end Filled
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric
