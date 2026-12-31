module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PrismLift
public import OAI.NumberTheory.Langlands.Score.SbScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankHomScore

/-!
# Prism sending respects cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith

variable {R : Arith} [Full R] (v : R.Place) [v.canSpec.Good] (A B : R.Bundle)

theorem LiftAt.cylinder {G : Score B.Cut} (h : G.Bounded) :
    liftAt v (A.tensor B) (G.lcyl A.gen) = (0 : v.Lat A).tensor (liftAt v B G) := by
  obtain ⟨a,ha,hg⟩ := h.exists_inRange
  have hm : (G.lcyl A.gen).InRange (-a) a := hg.mapScore _
  apply eq_of_le_of_rk_ge
  · apply LiftAt.le v hm (by linarith)
    intro t ht _
    have eq : (G.lcyl A.gen).ge t = (⊤ : A.Cut).tensor (G.ge t) :=
      (Sb.top_tensor ..).symm
    have k := strip_le v hg t ht
    rw [eq, Specialization.strip, Specialization.sp_top_tensor, ← Place.zero_tensor_grow]
    exact Place.Lat.tensor_mono le_rfl k
  · rw [Place.Lat.rank_tensor, Place.Lat.rank_zero, zero_mul, add_zero,
      LiftAt.rank v h, LiftAt.rank v hm.bounded]
    unfold Score.lcyl
    rw [RankHom.mean_mapScore]
    have eq : (Sb.pair A.gen B.gen).rightHom.scale = A.rank := Sb.rk_top _
    rw [eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
