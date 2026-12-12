module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketAppend
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs

/-!
# The fixed-vector theorem

Output of §B (paper 1) towards the common identification of
comparison torsors.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

def Fixed : Prop :=
  ∀ (geo : GeoPred) (t : Sys ⊥ Unit),
    GeoClosed geo → t.EtTate →
    M.Measures geo t BAppend →
    TateSquare t →
    AllRat geo (fun _ _ _ X => X.IsDeRham) →
    FixedVectorAll geo

end OAI.NumberTheory.Transcendence.MumfordTate.B
