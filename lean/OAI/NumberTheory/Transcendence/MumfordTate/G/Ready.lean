module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.Comparing
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Established
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.G.Arch
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase
import OAI.NumberTheory.Transcendence.Groups.RSys.Transport
import OAI.NumberTheory.Transcendence.Groups.BotTwist

/-! # Assembly for actual systems -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open MumfordTate Deep Groups

namespace Deep.PP

/-- All prerequisites to run comparison. -/
class Ready (pp : PP) : Prop where
  established : G.Established (Geometric pp) tateSys

lemma established (pp : PP) [Ready pp] :
    G.Established (Geometric pp) tateSys := Ready.established

lemma ready_realGeometry (pp : PP) [Ready pp] : pp.RealGeometry where
  geo := pp.established.toRealGeo

end Deep.PP

namespace MumfordTate.G

class ReadyComparison : Prop where
  comparing (pp : PP) [pp.Ready] : pp.Comparing

theorem ReadyComparison.assemblyStep (hc : EstablishedComparison) : ReadyComparison where
  comparing pp _ := ⟨hc _ _ pp.established⟩

/-- Existence node. -/
def ReadyExists : Prop := ∃ pp : PP, pp.Ready

end MumfordTate.G

namespace MumfordTate

lemma ArchTheorem.of_pp (pp : PP) [pp.RealGeometry] [pp.Comparing] :
    ArchTheorem where
  comparison {_} hk _ _ _ _ hx :=
    Liftable.archComparison hk (hx.liftable pp) pp.comparison pp.realGeo.toBasic rfl

theorem ArchTheorem.assemblyStep (he : G.ReadyExists) [G.ReadyComparison] : ArchTheorem := by
  obtain ⟨pp, _⟩ := he
  have := pp.ready_realGeometry
  have := G.ReadyComparison.comparing pp
  exact .of_pp pp

theorem HComparisonTheorem.assemblyStep [ArchTheorem] : HComparisonTheorem where
  comparison hx := (ArchGeometric.comparison hx le_rfl).hComparison
  transport {n} _ _ {σ} _ _ h := by
    refine h.toMatches.transport ?_
    rintro _ _ _ _ _ c ⟨Z, hz, rfl, rfl⟩
    have hz' := ArchGeometric.comparison (hz.base (L := qbar) bot_le) le_rfl
    rw [hz'.group_eq_of_qbar rfl]
    exact ((hz.comparison bot_le).transport_self (.bot σ) c).congr rfl

end MumfordTate
end OAI.NumberTheory.Transcendence
