module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

variable {A G : Type} {C D : Ac}

@[implicit_reducible]
def PlaceDiagram.map (p : PlaceDiagram C A G) (F : AF C D) : PlaceDiagram D A G where
  slab x := Win.map F (p.slab x)
  shrink x y := (Win.map F).map (p.shrink x y)
  jet r w J := Win.map F (p.jet r w J)
  send r w J s u K := (Win.map F).map (p.send r w J s u K)
  emit r w J x := (Win.map F).map (p.emit r w J x)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
