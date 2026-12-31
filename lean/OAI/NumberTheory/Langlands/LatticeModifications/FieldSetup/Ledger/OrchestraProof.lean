module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.OrchestraAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.PlaceTower
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.TuneOrchestra
import OAI.NumberTheory.Langlands.LatticeModifications.RepIntegral
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Above

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

theorem orchestra_via_rep [HaveRep] [HaveBridge] [HaveTrajectory] (P : PlaceTower) : OrchestraAPI where
  ready l := ⟨orchestra _, l.familyLaw⟩
  split S := S.rep.split
  pristine g := by
    intro p hp
    have h := g.good hp
    refine ⟨fun v => ?_, fun v => ?_, ?_⟩
    · let l : g.setup.Scope p := ⟨v, P.cast g.split v, P.norm_cast _ _, h.large,
        h.level, h.discF, h.discE, FieldSetup.Scope.one_le_log p h.large⟩
      exact l.unram
    · exact g.setup.same_Bv _ h.discF
    · exact g.setup.same_shearP p h.level

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
