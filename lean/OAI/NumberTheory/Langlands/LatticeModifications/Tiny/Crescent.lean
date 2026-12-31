module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Moon
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Manifest

/-!
# Tiny moon on port
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Mandate Filter _root_.Topology

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I}
  {P : Site l y}

/-- Availability for staff with a spare slot, paint-aligned unit charges,
and the canonical aperture rate. -/
def Crescent (j : Jubilee P) (r : Cab M P) (a : Staff M) : Prop :=
  HasRole r.U (fun i => a.z.roles i \ a.x.roles i) →
  P.t.sched.paint P.X j.L.wx = P.t.sched.paint P.Y j.L.wy →
  ∀ q : Award (j.port r a) (j.starboard r a),
    q.amount = S.clock.kappa 0 P.s.w * Worth.mass j.Ω j.Ω →
    q.K.d = S.clock.totalDim →
    Moon (j.duo r a) (j.portCaller r a).fee (j.envelope r a.z) q

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
