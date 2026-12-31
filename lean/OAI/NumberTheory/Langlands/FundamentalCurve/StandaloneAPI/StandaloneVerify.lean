module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.StandaloneAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.OpticAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOptimizerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RubyLaws.RubyChi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.SeeSection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SeeLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.EyeLaws.EyeOps

/-! The eye rank is exact on visible subobjects, using optimizer. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem StandaloneAPI.verify [HaveTiltTrick] [KernelAPI] [LevelSourceAPI]
    [PenaltyAPI] [OpticAPI] [UnaryOptimizerAPI] :
    StandaloneAPI where
  perfect {B} _ _ {T} _ _ {_ _ _ _} hl hu _ _ hF {X S} h w hw := by
    have := h.ambient.isBundle
    obtain ⟨Y,hc,hr,e⟩ := UnaryOptimizerAPI.attains (A := Bundle.of X) hl hu hF h w
    have ho := hl.optic hF
    have hy := hl.source_good.sees_sat hF hc hr
    have Hi := ho.toRubyLaws.chi_le_eye ho.toVision (h.inf hy ho.toVision) hw
    refine ((ho.law hw).bound h.ambient S).antisymm ?_
    rw [e] at Hi
    exact Hi.trans (B.R.rk_mono ((ho.law hw).mono h.ambient inf_le_left))

end OAI.NumberTheory.Langlands.FundamentalCurve
