module

public import OAI.NumberTheory.ShaAV.Mark.Target
public import OAI.NumberTheory.ShaAV.Mark.Lifting
import OAI.NumberTheory.ShaAV.Smooth.Arith


public section

namespace SAV.Mark

variable [NNData] [NNTheory] [SmoothKit]

private lemma arc {X : AV} {K : OAI.NumberTheory.ShaFiniteness.Amb} (h : X.Defined K) :
    (X.param.arc 0).Rat K :=
  (X.param_defined h).rat_arc_zero h

variable [MetricKit] [DiscKit] [PacketKit]

instance : Lifting := lifting arc

instance [BertiniTheory] [Inner.PatchKit] [OAI.NumberTheory.ShaFiniteness.Pads] : Target := target arc

end SAV.Mark
