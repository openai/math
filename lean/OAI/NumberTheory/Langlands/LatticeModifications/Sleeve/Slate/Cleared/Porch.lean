module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Runway

/-!
# A slate clears the premium envelope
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


/-- Slate priced even after premiums.
Use `g = G*h` for reserve rate `G` and aperture `h`. -/
structure Slate.Cleared (b : Slate r) (g : ℚ) : Prop where
  dim (a) : S.clock.totalDim ≤ (b.side a).d
  light {a x u} : b.lease a x u → (b.side a).lights
  runway {a x u} : b.lease a x u → Runway P g a (b.side a).aperture x u
  lit {a w u} : (b.side a).turn w u → (b.side a).lights →
    XP.Live (P.side a) (b.side a).aperture w u
  dark {a w u} : (b.side a).turn w u → ¬ (b.side a).lights →
    (P.side a).White w ∧ u = 0
