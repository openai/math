module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Packet
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupClaims

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix

/-- Supply of actual rank-two planes for newforms. -/
def Packets (geo : GeoPred) : Prop :=
  ∀ (n : ℕ) (f : Newform n), ∃ p, PacketExpression geo f p

/-- Geometric system hypotheses. -/
structure Inputs (geo : GeoPred) (t : Sys ⊥ Unit) : Prop where
  basic : G.Basic geo t
  comparison : ComparisonAll geo
  tate : t.P.val () () = tpi
  packets : Packets geo

/-- Assembly node. -/
structure GroupBridge : Prop where
  claims {geo : GeoPred} {t : Sys ⊥ Unit} : Inputs geo t → Claims geo
  indexed {geo : GeoPred} {n : ℕ} {f : Newform n} {p : GL (Fin 2) ℂ} :
    PacketExpression geo f p → IndexedPeriod geo true ⟨n, f⟩ p

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
