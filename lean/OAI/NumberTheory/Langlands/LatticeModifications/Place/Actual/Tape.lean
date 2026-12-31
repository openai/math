module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Notes
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceHarp

/-!
# Picturing a year on a tape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Supply Lander
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Actual
variable (m : Actual B p)


/-- Singer of this tape. -/
abbrev singer : Vocalist B.rates p m.R.C :=
  ⟨m.tuner, m.geo, m.choir, m.outpost.rep, m.vocal⟩

variable [VelocityKit.{0}] (h : m.Polished) (s : g.Shop) (a : m.toPodium.Tuned g)
variable (r : (m.script S).Record)

abbrev recBook := ((m.issuer h).chart s r).book

/-- Positive-width spark. -/
def spark (v : Size) :
    Spark S m.singer.vox r.tray.badgeZoom (m.toPodium.gear h.back v.property) (m.recBook h s r) where
  amb := (m.issuer h).amb g r
  stamp A := m.toPodium.stamp h.back a v.property (shade r A)
  send := (m.issuer h).send s r
  seed A := r.plan (shade r A)

/-- Canonical tape via normalized spark widths. -/
def tape (l : S.Scope p) : Tape (m.plate h s l) m.singer.vox where
  spark y e := m.spark h s a y (Cloud.normalize e)

def harp (u : g.Ready) (v : Size) : Spark.Harp m.singer (m.spark h s a r v) where
  clef := m.toPodium.clef h.back v.property
  tuner A := chord a (m.toPodium.echo h.back v.property) (shade r A)
  pad e := deckle m.toPodium.cast u (e.zoom_in r.tray.badgeZoom)


theorem harp_valid (u : g.Ready) (v : Size) (mask) :
    (m.harp h s a r u v).Valid mask where
  sp _ _ := rfl
  factor _ _ := rfl
  matches' e _ := chord_pair a (m.toPodium.echo h.back v.property) u (e.zoom_in r.tray.badgeZoom)

omit [VelocityKit] [QLinear B.N] in
lemma seed_eq (A) : (m.issuer h).seed r A = r.plan (shade r A) := rfl

end Actual
end OAI.NumberTheory.Langlands.LatticeModifications.Place
