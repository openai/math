module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Van
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Shift

/-! # Collar in an actual year -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open PIT Supply Wall Cache Emission Peak Rees Teller Mandate

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {q : Nat.Primes} {l : S.Scope q} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {C : Ac.{0}} [Tensor C] {T : Theme I}
    {x : Years C T} {U : UFrame I} {m : T.Records} {p : x.Wide}

variable (v : Van U m (x.wide p m).lamp P)
variable (j : Jubilee P)
variable (h : Perch x U P.X P.Y m)

@[instance_reducible]
def collar : Collar h p j.H.table.forecourt.form where
  X := j.H.counter false j.X
  Y := j.H.counter true j.Y
  dx := (v.cab.till j.H false j.X).deposit
  dy := (v.cab.till j.H true j.Y).deposit
  H := j.L.hx
  J := j.L.hy

abbrev roles : Staff (x.machine m) :=
  ⟨h.jobX,h.jobY,h.jobP⟩

variable [Serre.Available.{0}]

abbrev duo :
    Duo (collar v j h).left (collar v j h).right (j.arena v.cab h.jobP) :=
  j.duo v.cab (roles h)

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
