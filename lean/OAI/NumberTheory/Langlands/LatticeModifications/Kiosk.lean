module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.ActualTag
public import OAI.NumberTheory.Langlands.LatticeModifications.OpalTreasury
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Candel
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Tranche
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty

/-!
# Kiosk: actual KH activation

Global signature at one Actual and Scope. Assumes a warranty (`h`) and
permit. For each *eligible* activation at this venue, and at each
width schedule of the bare lamps, deliver Brilliance on a horizontal
wedge and compatibility with splitting. The torch itself is standard,
using the literal physical opals (ribbons); it doesn't depend on
eligibility. Unlock arithmetic point activation and the upstairs switch.

API declaration only. Arithmetic results at a given daylight.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT KH _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filter

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}

namespace Place.Actual.Warranty

variable (h : m.Warranty s l H)

/-- Canonical currency. -/
abbrev treasury (o : Ribbon m.outpost S) : h.plate.actor.Treasury :=
  Backdrop.Opals.treasury o s (m.issuer h.polished).tailor

/-- Canonical horizontal torch. -/
abbrev narrow {I : Type} (e : I → ℝ) (r : I → Ribbon m.outpost S) :
    XP.Narrow (h.plate.film.years e) :=
  fun i => (h.treasury (r i)).torch (h.plate.views e i)

/-- Actual tag at this warranty. -/
abbrev tag : KH.Tag m.outpost h.plate := m.tag h.polished s l

end Place.Actual.Warranty

namespace KH

open Terrain
variable [Serre.Available.{0}] (D : Daylight S)

structure Kiosk (H' : Legend.Patch l) (h : m.Warranty s l H) : Prop where
  points : PointLights D m.outpost h.plate h.tag
  finUp : FinUp D m.outpost l
  tranche {I : Type} {U : UFrame I} {d : Deck U} {y} {T : I → Terrain l y} {t f g r e} :
    Held (o := m.outpost) h.plate d T t f g r e →
    Tranche (o := m.outpost) D H' d T t f g r (h.narrow e)

end KH
end OAI.NumberTheory.Langlands.LatticeModifications
