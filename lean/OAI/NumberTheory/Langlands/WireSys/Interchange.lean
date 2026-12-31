module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Interchange from independence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C)

theorem interchange [S.Independent] : S.ten.Interchange := by
  intro X X' Y f p q
  apply eq_of_le_of_rk_ge (S.ten.map_wr_rect_le f p q)
  have h : S.ten.rect p q ⊓ S.pre (f ▷ₐ Y) ⊥ = S.ten.rect (p ⊓ S.pre f ⊥) q := by
    rw [TensorPP.rect, TensorPP.rect, S.ten.cyl_inf, S.ten.cyl_pre, S.ten.cyl_bot,
      inf_right_comm]
  rw [rk_rect, S.rk_map_eq_sub, S.rk_map_eq_sub, h, rk_rect, rk_rect, sub_mul]

end OAI.NumberTheory.Langlands.WireSys
