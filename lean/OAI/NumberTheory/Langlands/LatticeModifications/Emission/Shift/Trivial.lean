module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-!
# Trivial shift

Criterion when the new years literally repeat the old years.
Then a shift can carry records by repetition, and all arrows sail by
repetition as well (no denominator).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter PIT Supply
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {U : UFrame I} {V : UFrame J}
variable [Serre.Available.{0}]
variable {S : Theme I} {b : U.Branch V} {x : Years K S}


namespace Shift

structure Trivial (k : Shift x b (x.pull b.base)) : Prop where
  links (m : S.Records) : k.Links m (m.pull b.base)
  sail (m : S.Records) (a d : I → Atom K Grade)
      (f : ∀ i, (x.rod m i).entry (a i) (d i)) :
    (k.calendar.scope m (m.pull b.base)).Sail a d f (fun _ => aid _) (fun j => f (b.base j))

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
