module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchParcel
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFExact

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

variable {L : T.Level}

theorem dotbundle (p : Point L.H) (V : L.H.Bundle) : p V.obj = V.rank :=
  (p.apply_bundle _).trans V.rank_eq_rk.symm

theorem dotwire (p : Point L.H) (X : B.R.N) : p (j L X) = r B X :=
  (dotbundle p (L.wire X)).trans (L.wire_rank _)

theorem FromOn.tensor {R : Arith} {U V : R.Bundle} {D E}
    (d : FromOn U D) (e : FromOn V E) : FromOn (U.tensor V) (D ⊗ₒ E) := by
  obtain ⟨q,hq⟩ := d
  obtain ⟨s,hs⟩ := e
  exact ⟨_, ((R.rightExact_right V.obj).map_epic hq).seq ((R.rightExact_left D).map_epic hs)⟩

open Tower.Level

variable (x : L.CompactPt)

theorem times [SlopeTensor B.R] (D E : L.H.C) (t) :
    x.slope (D ⊗ₒ E) t = x.slope D t * x.slope E t :=
  (x.eval.slope_iso ((i L).cT.mul D E).symm _).trans (x.eval.slope_tensor ..)

variable [SlopeKit B.R]

theorem flat (V : L.H.Bundle) (t) : x.slope V.obj t = V.rank :=
  (x.eval.slope_bundle ((i L).bundle V) t).trans ((i L).rank_eq _)

theorem like {D E : L.H.C} (e : IsoA D E) (t) :
    x.slope D t = x.slope E t :=
  x.eval.slope_iso ((i L).c.iso e) _

theorem less {V : L.H.Bundle} {D} (d : FromOn V D) (t) :
    x.slope D t ≤ V.rank := by
  obtain ⟨q,hq⟩ := d
  rw [← flat x V t]
  exact x.eval.slope_le_of_epic ((i L).exactC.map_epic hq) _

theorem anti (D : L.H.C) : Antitone (x.slope D) := x.eval.slope_anti _

variable [L.CompactLaws]

theorem flat_zero {D} (h : x.point D = 0) {t} (ht : 0 ≤ t) : x.slope D t = 0 :=
  le_antisymm ((anti x D ht).trans_eq ((x.slope_zero _).trans h))
    (x.eval.slope_nonneg ..)

theorem small {D E : L.H.C} {f : Mor D E} (hf : f.Monic) : x.point D ≤ x.point E := by
  rw [← x.slope_zero, ← x.slope_zero]
  apply le_of_tendsto_of_tendsto (x.eval.tendsto_trace_div _) (x.eval.tendsto_trace_div _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_le_div_of_nonneg_right (x.eval.trace_le_of_monic
    ((i L).exactC.map_monic hf) _) (Set.mem_Ioi.mp ht).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

