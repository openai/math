module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OpticAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.RubyLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RubyLaws.RubyBound
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.SeeSection

/-! Verification under upstream APIs. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter

theorem OpticAPI.verify [HaveTiltTrick] [DeviationAPI] [FocusSlopeAPI]
    [PenaltyAPI] [KernelAPI] [LevelSourceAPI] [Jet.SetupAPI] [Jet.SlotAPI] :
    OpticAPI where
  optic hl _ _ hF := {
    toRubyLaws := hl.rubyLaws hF
    toVision := hl.source_good.vision hF
    pair_bound hp hq ne hu hv huz hvz hg hn h1 h2 h3 := by
      simpa using (hl.engaged.rubyLaws hl.source_good hF).pair_bound hl.source_good
        (hl.source_good.focus_width hF hu) (hl.source_good.focus_width hF hv)
        hp hq ne hu hv huz hvz hg hn h1 h2 h3
  }

end OAI.NumberTheory.Langlands.FundamentalCurve
