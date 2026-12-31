module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Hub

/-! # Interface from a chart to hub comparisons at each horizontal cut -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

def HubAPI : Prop :=
  ∀ {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
    {A : Source s Ω D} {L : Panel.Law Ω} {C : Chart A} {ν},
    A.Good L → C.Law → FitsCut D ν → ∀ v : FinPlace P,
    Hub r D (rest D ν) (A.rooms v (C.row ν)) (C.mark ν) (C.digit ν) (C.digits ν)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
