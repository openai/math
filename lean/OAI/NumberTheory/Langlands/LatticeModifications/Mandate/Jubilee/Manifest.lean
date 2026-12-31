module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Package

/-!
# Envelope syntax

The year booklet envelope as actually offered, at the exact mixed pricing
and aperture of the jubilee. No assumptions (not even on jobs).
The frame uses mask cells and their masses with respect to the parent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


namespace Jubilee

open PIT Peak

variable (j : Jubilee P)

-- By design definitionally equal to Clerk.frame. Low syntax without
-- importing any frame lemmas.

abbrev frame : Ministry.Frame j.Ω j.R where
  n t := t.1
  mask _ x := j.scope.cell x
  area _ x := Worth.mass j.Ω (j.scope.cell x)
  pos _ x := j.scope.cell_pos x

variable {I : Type} {M : Machine I}

abbrev envelope (r : Cab M P) (z : Job M) :
    (j.arena r z).Envelope r.paid.lamp :=
  (j.Q r).envelope j.frame j.prices

end Jubilee
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
