module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.TicketEff
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.HodgeAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.A.ModelKit
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.PaidStep
import OAI.NumberTheory.Transcendence.Eff.Exact

/-! # Effective algorithms by integral search -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

open IntegralSearch Deep

theorem EDRHodge.assemblyStep [Accounting] [ETicket] [EDRSemi] [ESATheory] :
    EDRHodge where
  fil := by
    eff_intro' X i p x
    rw [Accounting.mem X i p x 0]
    eff

theorem PPDenomAll.assemblyStep [Accounting] [ETicket] [EDRSemi] [ESATheory] [ArtinKit] :
    PPDenomAll where
  denom pp _ := ⟨by
    eff_intro' X i x r
    eff_obtain N h : FIND N : ℕ, 0 < N ∧ Ticket r 0 (N • x)
    · eff_search
      · exact (Accounting.mem X i 0 x r).mp (by rw [Accounting.zero]; trivial)
      all_goals eff
    eff_use N
    · eff
    · exact ⟨h.1.ne', h.2.isDenom⟩⟩

end OAI.NumberTheory.Transcendence.Effective
