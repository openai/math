module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws.DetectShift

/-!
# Faithful motion action via kernel tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]
  [SecondCountableTopology T.K] [LevelSourceAPI] [HaveAtlas]

theorem faithful_action : Function.Injective T.D.action.act := by
  obtain ⟨A,hA,_⟩ := HaveAtlas.valid T
  intro x y e
  apply A.isTape.source_good.detectShift
  intro w hw f
  have hp := A.isTape.mem_kernel hw f
  have ex := A.isTape.eval_kernel hw f x
  have ey := A.isTape.eval_kernel hw f y
  rw [WireSys.SubRightAct.eval_of_mem _ _ hp] at ex ey
  change Level.full.D.action.act x = Level.full.D.action.act y at e
  rw [e] at ex
  exact ex.symm.trans ey

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
