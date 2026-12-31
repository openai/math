module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Job
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Call

/-!
# Unary syntax
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Supply Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

open PIT Peak
namespace Cab

variable {P : Site l y} {M : Machine I}
variable (r : Cab M P) (H : Head P) (d : Bool) (X : H.D.Rig)

@[instance_reducible]
def till : Period.Till (r.station (P.side d)) r.paid r.h (H.counter d X) where
  σ := _
  O := _
  era := r.period H.k.province d
  price := H.price d X
  sun := r.sun

variable (j : Job M) (h : P.side d → ℚ)

/-- Unary Peak Pod on the job's region and roles. -/
@[instance_reducible]
def pod : Pod H.table.forecourt.form M :=
  (r.till H d X).deposit.pod (j.wharf _) h

@[instance_reducible]
def caller : Caller (r.pod H d X j h) r.lamp :=
  (r.till H d X).deposit.caller (j.wharf _) h

end Cab
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
