module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Flare
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Helm
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Inflame
public import OAI.NumberTheory.RankCircuits.XL.Auto.Bridge
public import OAI.NumberTheory.RankCircuits.XL.Auto.Ihara
public import OAI.NumberTheory.RankCircuits.XL.Auto.Width
public import OAI.NumberTheory.RankCircuits.XL.Classic.Dream
public import OAI.NumberTheory.RankCircuits.XL.Classic.Finale
public import OAI.NumberTheory.RankCircuits.XL.Classic.Recital
public import OAI.NumberTheory.RankCircuits.XL.Cross.CofreeProof
public import OAI.NumberTheory.RankCircuits.XL.Cross.FanProof
public import OAI.NumberTheory.RankCircuits.XL.DL.Tempest
public import OAI.NumberTheory.RankCircuits.XL.DL.Wind
public import OAI.NumberTheory.RankCircuits.XL.EC.Endgame
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Geometry
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Coda
public import OAI.NumberTheory.RankCircuits.XL.GK.Exposure
public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Fork
public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Pale
public import OAI.NumberTheory.RankCircuits.XL.Gal.Woven
public import OAI.NumberTheory.RankCircuits.XL.Iw.BeamProof
public import OAI.NumberTheory.RankCircuits.XL.Iw.GearProof
public import OAI.NumberTheory.RankCircuits.XL.Modularity
public import OAI.NumberTheory.RankCircuits.XL.Patch.Gate
public import OAI.NumberTheory.RankCircuits.XL.Pit.Chart
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Library
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Proof
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Weights
public import OAI.NumberTheory.RankCircuits.XL.Reef.GeometryProof
public import OAI.NumberTheory.RankCircuits.XL.Reef.JettyProof
public import OAI.NumberTheory.RankCircuits.XL.Reef.LedgeProof
public import OAI.NumberTheory.RankCircuits.XL.Seed.Swoop
public import OAI.NumberTheory.RankCircuits.XL.Silk.ReesSpin
public import OAI.NumberTheory.RankCircuits.XL.Sys.Clapper
public import OAI.NumberTheory.RankCircuits.XL.Sys.Landfall
public import OAI.NumberTheory.RankCircuits.XL.Sys.Radiance
public import OAI.NumberTheory.RankCircuits.XL.Sys.Rain

public section
namespace OAI.NumberTheory.RankCircuits.XL.Assembly

-- Symbol and classical foundations
scoped instance : Auto.Germs := Auto.germs
scoped instance : Auto.Ihara := Auto.ihara
scoped instance : Auto.Width := Auto.width
scoped instance : Auto.Cofree := Cross.cofree
scoped instance : Iw.Beam := Iw.beam
scoped instance : Cross.Fan := Cross.fan
scoped instance : Analytic.Lantern := Quasi.lantern
scoped instance : Quasi.Criterion := Quasi.criterion
scoped instance : Classic.Voice := Classic.voice
scoped instance : Classic.Reverie := Classic.reverie

-- Geometry
scoped instance : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted := Quasi.weighted
scoped instance : Analytic.Generic := Analytic.generic
scoped instance : Analytic.FiberAPI := Analytic.fiberAPI
scoped instance : Analytic.Sparks := Analytic.sparks
scoped instance : GK.Envelope := GK.envelope
scoped instance (F : Type*) [Field F] : Silk.MicAPI F := Silk.micAPI F
scoped instance : Fiber.Geometry := Fiber.geometry
scoped instance : Fiber.Spec := Fiber.spec

-- Arithmetic
scoped instance : Seed.Ells := Seed.swoop.1
scoped instance : Seed.Scout := Seed.swoop.2.1
scoped instance : North.Chebot := Seed.swoop.2.2
scoped instance : Sys.Bell := Sys.bell
scoped instance : Gal.AtP := Pit.atP
scoped instance : Gal.Inertia := Gal.Lode.inertia_law
scoped instance : Gal.Twist := Gal.Lode.twist_law

-- Compatibility
scoped instance : Sys.Sea := Sys.rain
scoped instance : Sys.Current := Sys.water
scoped instance : Sys.TyphoonLaw := DL.typhoonLaw
scoped instance : Sys.Euler := DL.euler
scoped instance : Classic.Concert := Classic.Music.concert
scoped instance : Reef.Geometry := Reef.geometry
scoped instance : Reef.Ledge := Reef.ledge
scoped instance : Reef.Jetty := Reef.jetty

-- Patching
scoped instance : Iw.Gear := Iw.gear
scoped instance [Gal.TW] : Gal.Loom := Gal.loom
scoped instance [Gal.TW] : Patch.Standard := Patch.standard
scoped instance [Gal.TW] : Sys.Jump := Sys.jump

theorem combine [Gal.TW] [EC.Spinnaker] [Seed.Octagon] : Modularity :=
  fun E _ => EC.modular E

end OAI.NumberTheory.RankCircuits.XL.Assembly
