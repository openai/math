module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Stop
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Booth

/-!
# Pricing at a round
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

open Peak Rees LongBridge

/-- Pod abbreviations. -/
abbrev west (r : Cab M P) (e : Staff M) (j : Jubilee P) :=
  r.pod j.H false j.X e.x j.L.hx
abbrev east (r : Cab M P) (e : Staff M) (j : Jubilee P) :=
  r.pod j.H true j.Y e.y j.L.hy

variable {t : Spindle P} {z : Worth.Mask S}

@[instance_reducible]
def Round.yaw (o : Round t z) (r : Cab M P) (e : Staff M) :
    YawPair (west r e o.j) (east r e o.j) where
  ray
    | false => t.axis false
    | true => t.axis true

variable [Serre.Available.{0}]

/-- Pressing prices at a chosen stage. -/
structure Press (r : Cab M P) (e : Staff M) (j : Jubilee P) where
  dial : WheelDial r.U r.lamp
  booth : Booth (Worth.Mask S) dial (west r e j) (east r e j)
  duo : Duo (west r e j) (east r e j) (j.arena r e.z)
  crest : High (j.arena r e.z)

abbrev Printshop (r : Cab M P) (e : Staff M) := ∀ j, Press r e j

variable {r : Cab M P} {e : Staff M} {j : Jubilee P}

abbrev Press.B (p : Press r e j) := p.booth.bourse j.Ω

namespace Boost

variable (m : Boost P) (J : UFrame ℕ) (b : Slate r)
    (c : Census) (g : Sovereign) (h : ℚ) (w : Printshop r e)

variable {m} in
abbrev Stands {i} (o : m.RoundAt i z) (a : Bool) (x : Qty) (u : ℚ) :=
  let p := w o.j
  Stop p.B p.duo p.crest h (m.d i a) a ((o.yaw r e).ray a) x u (m.earn o a x)

/-- Stop positions and crossings at the chosen rounds. -/
structure Poised : Prop where

  stops {z a x u} : Thick z → b.lease a x u →
    ∀ᶠ i in J.f, ∀ o : m.RoundAt i z, m.choose o → o.j.Valid c g → Stands h w o a x u
  crosses {z a x u u'} : Thick z → b.lease a x u → b.lease (!a) x u' → b.cross a x u u' z →
    ∀ᶠ i in J.f, ∀ o : m.RoundAt i z, m.choose o → o.j.Valid c g →
      Stands h w o a x u → Stands h w o (!a) x u' →
      Crossing (w o.j).B (r.station P.F) h (o.yaw r e) (m.d i) a x u u'
