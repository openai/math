module

public import OAI.NumberTheory.Langlands.Stock.Synth
public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.Stock.Tight

/-! # Console extra properties -/

public section

namespace OAI.NumberTheory.Langlands.Stock

/-- Console capabilities: tightness and quantitative detection of the passive part. -/
class Ensemble : Prop where
  complete {K H : Ac.{0}} [Tensor K] [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
      {S : Store.{0}} {B : ChartBook S} {m : TFun K H} {L : PackOn B K}
      (x : Console m L) :
    x.w.Tight m ∧ ((WireSys.ofCategory H).Attained → x.w.Inert)

namespace Console

variable {K H : Ac.{0}} [Tensor K] [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {S : Store.{0}} {B : ChartBook S} {m : TFun K H} {L : PackOn B K}
    (x : Console m L)

theorem tight [Ensemble] : x.w.Tight m := (Ensemble.complete x).1

theorem inert [Ensemble] [(WireSys.ofCategory H).Attained] : x.w.Inert := (Ensemble.complete x).2 inferInstance

end Console
end OAI.NumberTheory.Langlands.Stock
