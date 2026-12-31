module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Council
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Outlook
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Scene

/-!
# Jubilee: scoped pairing

This will give an aperture price frame on the turret (and masks).
With a wheel and a posting it gives the peak arena on those choices.
The envelope and duo ramps will be filled over this setup. A Jubilee
does not choose jobs; it is suitable for using with many different
jobs in one year, and does not even choose a wheel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open PIT Peak

structure Jubilee (P : Site l y) extends Pairing P where
  scope : LongBridge.Scope (Worth.mass Ω) Ω

namespace Plot

variable {I : Type} {M : Machine I}

/-- The floor at the plot eagle. -/
abbrev Q (q : Plot P) (r : Cab M P) := r.floor q.e

end Plot

@[instance_reducible]
def Pairing.council {I : Type} {M : Machine I} (q : Pairing P) (r : Cab M P) (z : Job M) :
    LongBridge.Council q.T.path.air.shape M where
  wharf := z.wharf r.wheel
  mask := r.paid.mask
  m := q.m

namespace Jubilee

variable (j : Jubilee P)

abbrev R : Turret := j.scope.R

variable {I : Type} {M : Machine I}

abbrev arena (r : Cab M P) (z : Job M) := (j.council r z).arena j.R

end Jubilee

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
