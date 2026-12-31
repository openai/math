module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.TransverseBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FeesTotal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole

/-!
# Physical inputs to transverse pricing
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)

variable [HaveCompact] [B.Valid] [T.Valid] [B.R.TotalOnKit] [B.R.SlopeKit]

public theorem feeLift
    (hd : ∀ (L : T.Level) (z : L.Z) (X : L.H.C),
      L.H.deg ((L.D.translate false z).c X) = z.scale * L.H.deg X) :
    T.FeeLift where
  lift := by
    refine ⟨(isBoundedSize_residual (HaveCompact.coprime B)).toIsTorsionSize.length, ?_⟩
    intro L X _
    change Arith.residual _ ((L.horiz false).realize.c X) = _
    rw [Arith.residual,(L.horiz false).realize.deg_eq,L.transverse_eq]
    rfl
  tr L z X := by
    rw [L.transverse_eq,L.transverse_eq,hd]
    rw [mul_sub,← tsum_mul_left]
    exact congrArg (_ - ·) (tsum_congr (fun v => L.compactLength_translate v z X))
  bound L X := L.isBoundedSize_transverse.le_deg X
  strict L X Y f hf := by
    have := hf.rat.torsion_fee
    rw [← degLength_pole,L.transverse.pole_eq hf.rat,L.H.degLength.pole_eq hf.rat,
      TorsionLength.debit,TorsionLength.debit,degLength_apply]
    exact congrArg _ ((L.transverse_eq_deg_of_point _).mpr fun x => (hf.strictAt x.point).eq)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
