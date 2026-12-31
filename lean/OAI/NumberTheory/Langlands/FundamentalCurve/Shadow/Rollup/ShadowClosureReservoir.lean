module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.ShadeReservoir
public import OAI.NumberTheory.Langlands.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup

open ArithmeticIntersections.Arith
public theorem reservoir (B : Base) [B.Valid] : Reservoir B.R := by
  have := LimitsAPI.proved
  have := DiagonalAPI.proved
  intro I U _ hI J X hJ
  obtain ⟨Λ,ec⟩ := B.exists_ec
  obtain ⟨_, _, _, _, _, _, _, _, ⟨d⟩, ⟨F⟩⟩ :=
    ec.smallLimit U (hI.trans_lt ec.large.cof_gt)
  exact reservoir_step B.R.reg_of_coherent d F X (hJ.trans_lt ec.large.cof_gt)
