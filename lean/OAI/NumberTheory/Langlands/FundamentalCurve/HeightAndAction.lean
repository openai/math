module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Height
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotConclusion.SlotConclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Pairing

import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.TowerConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightClosureSlotConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Forms
open scoped ED.Standard Forms.Actual FCScalar

theorem slotConclusionActual : SlotConclusion := by
  exact slotConclusion

namespace Tower
open Level

attribute [local instance] HaveCompact.proved HaveLevelScores.proved

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]

theorem heightAndAction : T.HeightAndAction := by
  have := haveWave
  exact T.heightAndAction_of T.heightConclusion

variable [SecondCountableTopology T.K]

theorem hasHeightSpace (o) :
    T.HasHeightSpace o (curveFC (T := T) o).solo.forms := by
  have := haveOmega B.k
  exact T.hasHeightSpace_of o T.heightAndAction _

theorem heightSpace : T.HeightSpace := by
  exact ⟨⟨numbered _⟩,fun _ => ⟨_,T.hasHeightSpace _⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
