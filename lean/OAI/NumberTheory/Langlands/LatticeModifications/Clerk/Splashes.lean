module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pool

/-! The cubical cost in payer units per cell mass. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Worth Cube

variable {D : ℕ} {Y : Fin D → I → Tokens} {E : Battery M}
variable (Q) (T : Scope Ω) (k : T.R.Pick)

/-- Those deadlines that must be generated at the picker. -/
abbrev tax (d : Bool) (j : ℚ) (f : e.P.O.Fee) (w : ℕ) (t : T.R.T)
    (b : Bool) (v : Vtx D) :=
  schedule Q T d ((w + level v) • f) j t (k t) b

/-- The required last-layer KS statement, priced by
ν in marker units per picked-cell mass. Iterated filter. -/
def Splashes (d : Bool) (j : ℚ) (f : e.P.O.Fee) (w : ℕ)
    (m : I → Marker) (A : Vtx D → I → Tokens) (op : ∀ b, StepOp (Y b) E) :=
  Tendsto (fun u : T.R.Year I =>
    let t := u.1
    let i := u.2
    let p := tax Q T k d j f w t
    (L i).ν (tooth op (p false) (p true) i (fun v => A v i) D) /
      r.unit m i / mass Ω (T.mask k t))
    (T.R.frame r.U).f (𝓝 0)

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
