module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gateway.Criteria
public import OAI.NumberTheory.Langlands.LatticeModifications.Inner

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gateway

open Moray
open scoped AG.Concrete Concrete
set_option autoImplicit false

variable [DayKit] [Reamp.{0}] (t : Day)
    {I : Type} {U : UFrame I} {q : Dais.Topic t.W}
    {C : Worth.Patch t.S} {i : q.Pad U} {R : q.Recipe i}
    {M : Salon q.g} {a : ℚ}
    {J : t.S.Leg → Bool} {m : t.S.Emb → ℕ}
    {c : (q.g.shape q.g.base).Center} {z : c.Quill} {s : c.Pavilion} {ink : c.Ink}
    {j : c.Jamboree z s ink}

theorem reach (ticket : q.Ticketed t.d t.r C i R)
    (w : q.Window t.d t.r M a) (d : Direct q.g J m) (mar : Marco M j) :
    let H := q.station M a i R
    Common t H C J m j ∧
      (M.flare.Festival t.r →
        (q.ribbon.F = q.s.G 1 → Broad t H C J m j) ∧
        (q.s.G 1 ⊆ q.P.face → Slim t H C J m j (q.s.G 1) q.s.zone)) := by
  intro H
  have c₀ : Common t H C J m j := ⟨ticket.serves w, d, mar⟩
  refine ⟨c₀, fun f => ⟨?_, ?_⟩⟩
  · exact fun h => ⟨c₀, ticket.premium w f h⟩
  · exact fun h => ⟨c₀, f, ticket.license.outer w h, ticket.license.thinX⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gateway
