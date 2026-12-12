module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Ready

/-!
# Assembly for actual systems associated with comparison models
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G
open Deep

/-- Geometric and measurement inputs on comparison models. -/
class ModelReady : Prop where
  ready (pp : PP) [pp.Model] : pp.Ready

/-- Comparison theorem for systems associated with comparison models. -/
class ModelTheorem : Prop where
  final (pp : PP) [pp.Model] : Final (Geometric pp) tateSys

theorem ModelTheorem.assemblyStep [ModelReady] (h : EstablishedTheorem) : ModelTheorem where
  final pp _ := by
    have := ModelReady.ready pp
    exact h _ _ pp.established

end OAI.NumberTheory.Transcendence.MumfordTate.G
