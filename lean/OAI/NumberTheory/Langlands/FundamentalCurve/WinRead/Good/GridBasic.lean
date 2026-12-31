module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Grid
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Good

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
    {p : WinRead S} {d : ℝ} (g : p.Good d)

include g

theorem mark_eq_of_clip {a b}
    (h : min (max d 0) (max a 0) = min (max d 0) (max b 0)) :
    p.mark a X = p.mark b X := by
  have r : rk (p.mark a X) = rk (p.mark b X) := by
    rw [g.rk_mark,g.rk_mark]
    congr 1
    have aux (x y : ℝ) : max (x-y) 0 = x - min x y := by
      grind
    rw [aux,aux,h]
  rcases le_total a b with k|k
  · exact (eq_of_le_of_rk_ge (g.anti k X) r.le).symm
  · exact eq_of_le_of_rk_ge (g.anti k X) r.ge

theorem voids_zero {α β : Type} (hd : d ≤ 0) (m t) (h : α → S.pred X) (v : β → S.pred X) :
    p.voids m t h v = 0 := by
  rw [voids, gap_eq_zero.mpr _, zero_div]
  exact (eq_of_le_of_rk_ge le_top (by
    rw [g.rk_top, max_eq_right hd, zero_mul]; exact p.rk_nonneg _)).ge

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Good
