module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
public import OAI.NumberTheory.Langlands.Stock.RoteConsole
import OAI.NumberTheory.Langlands.Active.Plucks.Pluck

/-!
# The all-rank outfit acts
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

variable {K N : Ac.{0}} [Tensor K] [Tensor N] [Abel N] [Measured N]
  {Ω : Store.{0}} {B : ChartBook Ω} {S : WireSys K} {M : PackOn B K}
  (d : RankDress S M)

theorem wears [TensorMeasured N] [Law.PortCriterion]
    (t : TFun N K) (h : (t.seq d.m.wire).External) :
    (d.armor.eye ()).active.Rote (t.seq d.expand) := by
  have h₁ : d.console.w.A.Plucks d.m.wire.contract d.center.A :=
    fun {_ _} f z => d.console.w.pull_wr _ f z
  exact h₁.restrictRote (r := t.seq d.m.wire.expand) (d.console.rote _ h)

theorem expand_rank (X : K) :
    d.armor.B.rank (d.expand X) = len d.m.cat (d.m.wire X) :=
  d.console.rank_eq _

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
