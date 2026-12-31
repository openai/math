module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel

/-!
# Sound years have good sparks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Actual
variable (m : Actual B p)

variable [VelocityKit.{0}]
variable (h : m.Polished) {s : g.Shop} (k : m.toPodium.Charter s)

theorem spark_good {r : (m.script S).Record} (sound : r.Sound) (v : Size) :
    (m.spark h s k.tuned r v).Good (B.fuel S) r.tray.badges := by
  have q := ((k.key (m.issuer h)).shiny.valid r sound).quotient
  exact {
    shifts A _ := m.toPodium.stamp_shifts h.back k.tuned v.property (shade r A)
    factor A _ := m.toPodium.stamp_factor h.back k.tuned v.property (shade r A)
    epi _ hs := ⟨_, q.split hs⟩
    ker _ hs := (m.issuer h).kernel k sound hs h.back v.property
    square := fun e => q.mul e
    weaves e _ := m.toPodium.stamp_weaves h.back k.tuned v.property k.ready
      (e.zoom_in r.tray.badgeZoom) }

end Actual
end OAI.NumberTheory.Langlands.LatticeModifications.Place
