module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Placard
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs

/-!
# Stereo: the prospectus

Pose-year unary signet auctions bundled at an Era sticker. Kept separate
for M0–M1 shared syntax.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Almanac Anchor Supply

variable {I : Type}

abbrev Sticker.word (t : Sticker I) (tray : I → Tray) : I → Sigils :=
  fun i => ((tray i).base (t.bag i)).withZoom (tray i).badgeZoom

abbrev Sticker.shipment (t : Sticker I) (x y : ℕ) (tray : I → Tray) : I → Shipment :=
  fun i => ⟨(t.onSlots {x}).word tray i, (t.onSlots {y}).word tray i, t.word tray i⟩

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {a : S.QuakeShape} [GenericKit.{0}] [VelocityKit.{0}]

def prospectus (o : Outpost B) {l : S.Scope o.p} (b : Banner l a)
    (T : I → Terrain l (fun _ => a)) (s : I → Shipment) : Placard o b T s where
  x i c d p := Terrain.signet o (T i) d (j := b.x) c p (s i).x
  z i c d p := Terrain.signet o (T i) d (j := b.z) c p (s i).y


end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
