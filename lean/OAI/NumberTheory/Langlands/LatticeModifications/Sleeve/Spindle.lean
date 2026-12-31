module

public import OAI.NumberTheory.Langlands.LatticeModifications.CounterLedger
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head

/-!
# Spinning yaw rays at fixed heads
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve


open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}

/-- Fixed treasury choices across masks. The rays need not specify an
XP treasury (may be zero) on the dark side. -/
structure Spindle (P : Site l y) where
  H : Head P
  rig : Bool → H.D.Rig
  axis (a : Bool) : ℚ →+ (H.counter a (rig a)).Yaw

abbrev Spindle.Q (t : Spindle P) (a : Bool) := t.H.counter a (t.rig a)
