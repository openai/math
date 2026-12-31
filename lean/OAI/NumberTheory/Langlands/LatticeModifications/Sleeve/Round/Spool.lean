module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Spindle

/-!
# Rounds: jubilee variations over a shared spindle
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

set_option backward.isDefEq.respectTransparency.types false in
/-- A round staged at a chosen summit. -/
structure Round (t : Spindle P) (Ω : Worth.Mask S) where
  T : Track t.H
  σ : Summit T.path Ω
  i : σ.F.I
  u : σ.Deck false (t.rig false) i
  v : σ.Deck true (t.rig true) i
  L : Layout P
  scope : LongBridge.Scope (Worth.mass Ω) Ω

variable {t : Spindle P} {Ω : Worth.Mask S}

@[instance_reducible]
def Round.j (o : Round t Ω) : Jubilee P :=
  { o with H := t.H, Ω := Ω, X := t.rig false, Y := t.rig true }

