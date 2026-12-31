module

public import OAI.NumberTheory.Langlands.Faithful
public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Full cover by regular witness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections


open WireSys Transverse

variable {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
variable [WitnessAPI] [BaseStrongAPI] [BaseTailsAPI] [LieQuotientSeparationAPI]
variable [LevelCoverAPI] [TowerCompletionAPI]

theorem cover_via_witness [SecondCountableTopology T.K] :
    IsCover B T.D where
  complete := T.complete.complete
  continuous := T.complete.continuous
  fix := T.quotient_scalar.fix_fiber
  extends_scalar := T.quotient_scalar.comp_le
  scales := T.complete.scales
  dense := T.complete.dense
  regular := by
    have mass : B.R.wires.mass = len B.R.N :=
      funext fun X => mass_ofCategory B.R.G (B.R.nGen X)
    have := (BaseStrongAPI.strong B).universal.hasTransverse B.R.wires mass
    have : T.D.fiber.sub.sys.Complete := T.complete.complete
    have hc : T.D.fiber.IsContinuous :=
      T.complete.continuous.comp _ (continuous_const.prodMk continuous_id)
    have ht : Tails B.R.wires.mass := mass.symm ▸ BaseTailsAPI.tails B
    obtain ⟨X,hx,m,_,hl,he⟩ := WitnessAPI.regular_sub ht _ hc T.faithful
    exact ⟨X,m,hx,⟨hx.symm ▸ one_pos,hl,he⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
