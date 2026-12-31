module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

/-!
# Coarse overlaps

For coarse versions, we allow larger cells, not cut for dilations.
We still want the same edge weights as if we had first refined
and then aggregated.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

def Seg.inter (I J : Seg) : Seg :=
  ⟨max I.lo J.lo, min I.hi J.hi⟩

namespace Route

variable {V L ι κ : Type*}
variable (P : Route V L)
variable (Q : Meshed L ι) (U : Meshed L κ)

/-- Place contributes by partial or full overlap. -/
structure Overlap (z : Q.Vert) (h : U.Vert) (v : V) : Prop where
  active : v ∈ P.active
  label : P.frob v (Q.label z) = U.label h
  hit : (Q.seg z).Hit ((U.seg h).shift (P.logP v))

open Classical in
/-- Contribution per place to the overlap weight. -/
def overlapPortion (z : Q.Vert) (h : U.Vert) (v : V) : ℝ :=
  let J := (Q.seg z).inter ((U.seg h).shift (P.logP v))
  if P.Overlap Q U z h v then
    P.vol * (J.cost / Q.I.cost) / Q.S.card * P.lowShare Q.toSide U.toSide v
  else 0

def overlapWeight [Fintype V] (z : Q.Vert) (h : U.Vert) : ℝ :=
  ∑ v, P.overlapPortion Q U z h v

end Route

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
