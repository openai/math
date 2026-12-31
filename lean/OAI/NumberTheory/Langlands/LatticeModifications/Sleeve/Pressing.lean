module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press

/-!
# Actual press at each jubilee
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

open Peak Rees LongBridge
variable [Serre.Available.{0}]

/-- Actual printshop: use the lighthouse's booth at each jubilee. -/
abbrev press (r : Cab M P) (e : Staff M) : Printshop r e :=
  fun j => {
    dial := Clerk.dial (j.Q r)
    booth := Lighthouse.booth (j.Q r)
      ⟨j.H.price false j.X,false⟩ ⟨j.H.price true j.Y,true⟩
    duo := j.duo r e
    crest := (j.envelope r e.z).spectrum.lease Arena.Envelope.selection (j.arena r e.z).st
  }
