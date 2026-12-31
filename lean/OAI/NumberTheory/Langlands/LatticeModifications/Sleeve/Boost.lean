module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Round.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Stocking
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Pod

/-!
# Year auxiliary booster setup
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

/-- Choices over an auxiliary index. The chosen rounds and quoted earnings
can depend on masks; the spindle is held fixed over these rounds. -/
structure Boost (P : Site l y) where
  spindle : ℕ → Spindle P
  d : ℕ → Bool → ℚ
  choose {i z} : Round (spindle i) z → Prop
  earn {i z} : Round (spindle i) z → Bool → Qty → ℚ → ℝ

abbrev Thick (z : Worth.Mask S) := 0 < Worth.mass z z

namespace Boost

variable (m : Boost P)

abbrev RoundAt (i : ℕ) (z : Worth.Mask S) := Round (m.spindle i) z

abbrev D (r : Cab M P) (i : ℕ) (a : Bool) :=
  (r.till (m.spindle i).H a ((m.spindle i).rig a)).deposit

abbrev Q (i : ℕ) (a : Bool) := (m.spindle i).Q a
abbrev axis (i : ℕ) (a : Bool) := (m.spindle i).axis a

abbrev plates (r : Cab M P) (a : Bool) (i : ℕ) := vertical (m.D r i a) (m.axis i a)

variable (J : UFrame ℕ) (b : Slate r) (sh : Shades r.lamp r.bare.lamp)

structure Lit (a : Bool) (A : ℚ) (wide : ℚ → Bool → Plate r.lamp) (e : ℕ → ℚ) : Prop where
  wind : Wind (b.side a) J A wide (m.plates r a) e sh

  aim : ∀ᶠ i in J.f, XP.AimsAt (P.side a) A (m.axis i a) (m.Q i a).ledger.heading
  reserve : Tendsto (fun i => m.d i a) J.f (𝓝 0)
  le : ∀ᶠ i in J.f, e i ≤ m.d i a
  in_view {w u} : (b.side a).turn w u → XP.Live (P.side a) (b.side a).aperture w u
  open_view {x u} : b.lease a x u → ∀ᶠ i in J.f, ∀ v, Room (m.d i a) u v →
    XP.Live (P.side a) A (x.onSlots {P.s.slot a}) v

/-- Compatibility with the slate and unary plates. -/
structure Warm : Prop where
  dim (a) : S.clock.totalDim ≤ (b.side a).d
  yaw {a w u} : (b.side a).turn w u → ∀ᶠ i in J.f, (m.Q i a).ledger.live w (m.axis i a u)
  supports {a w u} : (b.side a).turn w u → (P.side a).supports w
  lit (a) : (b.side a).lights → ∃ A wide e, m.Lit J b sh a A wide e
  light {a x u} : b.lease a x u → (b.side a).lights
  white {a x u} : b.lease a x u → P.F.White x
  dead {z a x u} : ¬Thick z → b.lease a x u → b.xi a x u z = 0
  close {z a x u} : Thick z → b.lease a x u → ∀ ε, 0 < ε →
    ∀ᶠ i in J.f, ∀ o : m.RoundAt i z, m.choose o →
      Quiet (m.d i a) u (m.earn o a x) ε ∧ |m.earn o a x u - b.xi a x u z| ≤ ε

/-- Round choices staged for geometry. -/
def Staged (c : Census) (g : Sovereign) :=
  ∀ z, Thick z → ∀ᶠ i in J.f, ∃ o : m.RoundAt i z, m.choose o ∧ o.j.Valid c g
