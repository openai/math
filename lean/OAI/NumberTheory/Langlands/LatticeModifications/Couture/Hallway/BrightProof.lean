module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Globe
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
public import OAI.NumberTheory.Langlands.Stock.Ensemble
public import OAI.NumberTheory.Langlands.Stock.RoteConsole
public import OAI.NumberTheory.Langlands.Law.Main
public import OAI.NumberTheory.Langlands.TransverseStable
import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.TFun.Compresses.PromoteMeasured
public import OAI.NumberTheory.Langlands.ModelProperties
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.AttainOpposed

/-!
# Horizontal brightness

Extra power for a globe given completeness for attainment of the
passive wire system, e.g. in the horizontal-coefficient setting.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture

open WireSys

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X : WireSys B.N} [Reamp.{0}] [QLinear B.N.op]

variable (h : Hallway M g) (d : RankDress X.op M)
variable [Stock.Ensemble] [Law.PortCriterion] [Law.JoinAPI] [Law.CoupleAPI] [Law.AttainAPI]

theorem Hallway.bright_of_attained
    [AllLengths d.m.cat] [X.Attained]
    (s : HasSeed d.m.cat) (b : BatteryRich d.m.cat)
    {r : B.N.op → ℝ} (c : d.m.wire.Compresses r) :
    (h.globe d).Bright := by
  have : X.op.Attained := X.attained_opposed
  have : d.m.wire.wireSys.Attained :=
    -- Same transport as Retrolaw.Boost.
    (d.m.cut.inv d.m.surjective).attained (by
      rw [Emb.surjective_iff.mp (d.m.cut.inv_surjective d.m.surjective)]
      exact Sub.attainClosed_top)
  have := c.attained d.m.dense
  have j : Law.JoinPrinciple d.m.cat := Law.JoinAPI.join s
  exact {
    inert := d.console.inert
    current := show Pair.Current d.m.cat from ⟨j, Law.AttainAPI.attains s b, Law.CoupleAPI.couples j⟩
    rote := d.console.rote (.id _) (Law.realizable_own (AF.id _))
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Couture
