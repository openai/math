module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch

/-!
# KZ degree bound, specialized statement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open Set Filter Topology

open MumfordTate

/-- Paper 1 prop:A-degree (see separately `UnitsResult`). The bound for all
archimedean systems over qbar includes the bound for geometric systems over
number fields: restrict to archimedean realizations. -/
def DegreeBound : Prop := Degree.Result HGeometric

end OAI.NumberTheory.Transcendence.KZ
