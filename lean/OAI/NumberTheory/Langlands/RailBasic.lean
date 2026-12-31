module

public import OAI.NumberTheory.Langlands.LMS.Rail
public import OAI.NumberTheory.Langlands.EN.Print
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Rails and specialization -/

public section

namespace OAI.NumberTheory.Langlands

open EN Lab

variable {K : LabelKit} {C : Ac} [Tensor C] [Rows C]
    {S T : LMS C} {F : SGFun K.groupoid (Row.core C)}

theorem EN.Print.rail {G : Geo K} {t} (P : Print G S F t) : S.Rail F P.line where
  zero := P.line_zero
  line := P.isLine
  centered A t := P.centered (anchor G A t)
  push e t := by rw [line,← P.map_push,push_anchor,line]
  mul A B t := by rw [line,line,← P.map_tens,← anchor_prod,line]
  control e he s t h := by
    dsimp only
    rw [line,line,← P.map_tens,← P.map_push]
    exact congrArg P.app (G.anchor_control e he s t h)

namespace LMS.Rail

variable {c : ∀ A, ℝ → S (F.row A)} (h : S.Rail F c)
include h

theorem map (f : S.Solar T) (hf : ∀ A, IsGeoLine (fun t => f (c A t))) :
    T.Rail F (fun A t => f (c A t)) where
  zero A := dist_eq_zero.mp (by rw [f.dist_zero,h.zero,dist_self])
  line := hf
  centered A t := by
    rw [Centered, ← f.map_mul,f.dist_zero,f.dist_zero]
    exact h.centered A t
  push e t := by rw [← f.map_act,h.push]
  mul A B t := by rw [← f.map_mul,← f.map_act,h.mul]
  control e he s t hst := by
    dsimp only
    rw [← f.map_mul,← f.map_act,← f.map_act,h.control e he s t hst]

end LMS.Rail
end OAI.NumberTheory.Langlands
