module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.TraceLaw
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.LeafUse
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare

/-! The necessary condition carries across presentations. -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open Analysis.Langlands

open FundamentalCurve Sites Forms

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k]
  {D D' : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  {U : Setup D P} {U' : Setup D' P} {X : D.Test} {X' : D'.Test}
  [HaveOmega k] [IsSite D] [IsSite D'] [U.Good] [U'.Good]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {l : U.Leaf V} {l' : U'.Leaf V} {deg : P →ₗ[ℝ] ℝ}
  {F : DisplayMap D' D} {c : U.Compare U' F .id}

public theorem Transports.traceLaw
    (h : l.Transports l' c (.id ℝ V)) (r : l.Ready X) (r' : l'.Ready X')
    (w : l'.TraceLaw deg) (attain : ∀ t p, PSquare.trace t = deg p → (t,p) ∈ l.domain) :
    l.TraceLaw deg := by
  have e (t) : c.cmp.t.sections (l.tensor t) = l'.tensor t := by
    have q := h.tensor r r' t
    rw [PSquare.map_id] at q
    exact q
  refine ⟨fun a b g => w.injective ?_,attain _ _,?_⟩
  · rw [← e a, ← e b, g]
  · intro t p d g
    have gg := c.cmp.global_lift g
    rw [show c.cmp.gl (l.label (t,p)) = l'.label (t,p) from Prod.ext (e t) rfl] at gg
    exact w.necessary gg

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
