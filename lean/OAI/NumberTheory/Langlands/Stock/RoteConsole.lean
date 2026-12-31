module

public import OAI.NumberTheory.Langlands.Stock.Synth
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.TFun.Coeff
import OAI.NumberTheory.Langlands.Porthole.RoteAmp
import OAI.NumberTheory.Langlands.Porthole.RoteHome

/-! # Rote in the rank year -/

public section

namespace OAI.NumberTheory.Langlands.Stock

variable {K A : Ac.{0}} [Tensor K] [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    {S : Store.{0}} {L : ChartBook S} {v : PackOn L A}
    {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    [Law.PortCriterion]

lemma rote (W : Stock A S) [W.Sound]
    (g : (WireSys.ofCategory A).Amplifier v W.sys) (h : g.Full)
    (r : TFun B A) (w : r.External) : W.A.Rote r := by
  have : ∃ g : (Porthole.home A).sys.Amplifier v W.sys, g.Full := by
    rw [Porthole.sys_home]
    exact ⟨g,h⟩
  obtain ⟨a,b⟩ := this
  exact (Porthole.home A).amplify_rote W.port Sound.unit.symm a b
    (Porthole.home_rote r w)

lemma Console.rote {m : TFun K A} {t : PackOn L K} (x : Console m t)
    (r : TFun B A) (w : r.External) : x.w.A.Rote r :=
  x.w.rote x.amp x.full r w

end OAI.NumberTheory.Langlands.Stock
