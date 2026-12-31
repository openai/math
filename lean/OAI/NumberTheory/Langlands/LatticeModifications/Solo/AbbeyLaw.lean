module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Stairs
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Globe
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSector
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Score
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tally

/-!
# Qualification for creating

At a viable appointment with attained seat, if a charge is credited by
an exact writer at a narrow torch with the Loft (`Laud`), it qualifies
for the desired bare probe expansion at *any* illuminated booth and at a
cost controlled by *any* positive norm bound there (`Abbey.counts`).
This persists on norm-closed span (`Abbey.choir`).

This law is a target, not a proof that credits exist, nor of
continuity in any external parameters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture XP DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}]

namespace Pulp

variable {W : Palace S} {I : Type} {U : UFrame I}
variable (P : Pulp W) (G : Face)

abbrev chapel (i : (P.seat.script.theme I).Pad U) (c : Seal.Mode) :=
  (P.seat.years I).venue U c G i.data

variable (i : (P.seat.script.theme I).Pad U) (c : Seal.Mode)

def Laud (χ : (P.chapel G i c).C.Obj → ℂ) : Prop :=
  ∃ o a rate, P.Loft G o a rate ∧
    ∃ z, ∃ s : BP.Spec (Option G), ∃ k, s.exact ∧ BP.Score c (railPath G)
      ((P.seat.lights o I).gadget U G a i.data z) s k χ

def Chorus (χ : (P.chapel G i c).C.Obj → ℂ) : Prop :=
  ∃ z ∈ G.cone.tube, ∀ ε : ℝ, 0 < ε →
    ∃ y ∈ Submodule.span ℂ {y | P.Laud G i c y}, (P.chapel G i c).Funds z ε (χ - y)

end Pulp

variable [Db.Law]

class Abbey (W : Palace S) : Prop where
  counts {P : Pulp W} {I : Type} {U : UFrame I} {G : Face}
      {i : (P.seat.script.theme I).Pad U} {c : Seal.Mode}
      {χ : (P.chapel G i c).C.Obj → ℂ} :
    P.Viable → P.seat.sys.Attained → U.CI → G.Nonempty →
    (P.patch I).Fits ⊤ G P.face i →
    P.Laud G i c χ →
    Counts (W.hall.globe P.seat.dress) U G i.data c χ
  choir {P : Pulp W} {I : Type} {U : UFrame I} {G : Face}
      {i : (P.seat.script.theme I).Pad U} {c : Seal.Mode}
      {χ : (P.chapel G i c).C.Obj → ℂ} :
    P.Viable → P.seat.sys.Attained → U.CI → G.Nonempty →
    (P.patch I).Fits ⊤ G P.face i →
    P.Chorus G i c χ →
    Counts (W.hall.globe P.seat.dress) U G i.data c χ
  widen {P : Pulp W} {I : Type} {U : UFrame I} {G : Face}
      {i : (P.seat.script.theme I).Pad U} {c : Seal.Mode}
      {z y : G → ℂ} {K : ℝ} :
    P.Viable → P.seat.sys.Attained → U.CI → G.Nonempty →
    (P.patch I).Fits ⊤ G P.face i →
    z ∈ G.cone.tube → y ∈ G.cone.tube → 0 < K →
    ∃ L : ℝ, 0 < L ∧ ∀ {χ : (P.chapel G i c).C.Obj → ℂ},
      (P.chapel G i c).Funds z K χ → (P.chapel G i c).Funds y L χ

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
