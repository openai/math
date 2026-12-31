module

public import OAI.NumberTheory.Langlands.Port.PortObserve
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.Port.PortRedLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.DegreeCylinder

/-! # Observe amplified cuts -/

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith

private theorem passive_deg {R : Arith} {A B D : R.Bundle}
    (hs : B.deg * A.rank = A.deg * B.rank) (ha : 0 < A.rank)
    (e : IsoA (A.tensor D).obj B.obj) : D.deg = 0 := by
  have h : B.deg = A.deg * D.rank := by
    apply mul_right_cancel₀ ha.ne'
    rw [hs, ← passive_rank_mul e]; ring
  have h' : B.deg = A.rank * D.deg + A.deg * D.rank := by
    refine (R.deg_iso e).symm.trans ((R.deg_tensor ..).trans ?_)
    rw [show R.rk A.obj = A.rank from R.rank_iso A.iso,
      show R.rk D.obj = D.rank from R.rank_iso D.iso]; rfl
  rw [h', add_eq_right, mul_eq_zero] at h
  exact h.resolve_left ha.ne'

public theorem observe : Observe where
  len_sup_cut := eval_len_sup_cut
  d_cut_of_slope {R} _ {A B} p hs hb X := by
    have ha := p.source_pos hb
    obtain ⟨D,e,rfl⟩ := p.exists_bmk
    rw [← passive_rank ha e, cut_bmk]
    refine ((A.tensor D).d_map_iso B e _).trans ?_
    have h := A.degree_left D X
    rw [Sb.pair_left, Bundle.degree_apply, Bundle.degree_apply, Bundle.degree_apply,
      Sb.rk_top, D.d_top, passive_deg hs ha e, EReal.coe_zero, zero_mul, add_zero] at h
    exact h.trans (mul_comm ..)

end OAI.NumberTheory.Langlands.Port
