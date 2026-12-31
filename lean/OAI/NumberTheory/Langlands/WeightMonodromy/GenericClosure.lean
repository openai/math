module

public import OAI.NumberTheory.Langlands.WeightMonodromy.GenericAPI.GenericAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Deeper
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.ArithmeticGeometry.Langlands.SplitGenericBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Theorem
import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReadyFinal
import OAI.NumberTheory.Langlands.PNT.ClosureChebotarev
import OAI.NumberTheory.Langlands.PNT.Disc

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open _root_.Filter Generic

theorem deepAPI : DeepAPI := by
  exact @run waveReady PNT.chebotarev PNT.discBound

theorem genericAPI : GenericAPI := by
  constructor
  intro F _ _ p _ X ι E β h hb
  obtain ⟨M,_,_,f,hg,hl⟩ := stabilize X
  let := deepAPI
  obtain ⟨b,solid⟩ := seed (DeepAPI.solidInk M) hl (h.galRes f) (hb.galRes f h.finitelyRamified)
  have main : ∀ᶠ v in splitGenericPlaces F,
      IsIntegral ℤ (X.aFrobTrace v / v.p.val) ↔ b := by
    apply eventually_splitGenericPlaces_powerSaving_iff.mpr
    refine ⟨M,_,inferInstance,f.base,hg,?_⟩
    have tran := h.finitelyRamified.eventually_aFrobTrace_galRes f
    filter_upwards [eventually_powerSavingPlaces_iff.mpr solid,
      powerSavingPlaces_le_degreeOne tran] with w hw hr
    rw [←hr.1,FinPlace.p_restrict]
    exact hw
  rw [eventually_splitGenericPlaces_iff] at main
  cases b
  · right
    filter_upwards [main] with q hq v hv
    simpa [hv] using hq v hv
  · left
    filter_upwards [main] with q hq v hv
    simpa [hv] using hq v hv

end OAI.NumberTheory.Langlands.WeightMonodromy
