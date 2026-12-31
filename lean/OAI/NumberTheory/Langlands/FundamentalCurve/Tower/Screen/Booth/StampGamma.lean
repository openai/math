module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothCapacity
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.StageGamma
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchGamma
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GammaCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle

/-!
# Γ gives perfect product samples
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}
    (b : U.Booth s)
    (A : T.Atlas) [A.Valid]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI]
    [A.Unit] [U.R.Coherent]
    [KernelAPI] [PenaltyAPI] [HaveTiltTrick]

theorem stamp_Γ {w} (hw : 0 < w)
    {X} {x : (U.bundle X).Cut} (hx : (U.bundle X).Rational x) :
    b.Stamp A hw ((U.bundle X).sat x) (A.Γ y hw.le (U.see x)) := by
  have hr := b.r.rational_cut hx
  rw [b.lit.cut] at hr
  constructor
  · exact A.stages_Γ y hw.le ((b.shows _).mp ⟨_,rfl⟩)
  · rw [b.r.sub_sat hx, b.lit.cut]
    exact b.e.watches_Γ A hw (b.focus_le A hw) _ hr
  · rw [b.capacity, b.r.sub_sat hx, b.lit.cut,
      b.e.rank_Γ, A.mult, one_mul, hr.capacity_sat]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
