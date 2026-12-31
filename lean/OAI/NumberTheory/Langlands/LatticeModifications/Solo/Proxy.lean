module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias

/-!
# Proxy entry

Price a slimmer palette with an aperture reached by walking
to a pad suitable for both. Both palettes under the **same**
appointment face.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}

variable [Serre.Available.{0}] [Reamp.{0}]

namespace Pulp

open _root_.CategoryTheory

abbrev rankProxy (P : Pulp W) (mode : Seal.Mode)
    (G₀ G : Face) {I : Type} {U : UFrame I} (i j : P.SeatPad U) :=
  (bareDepot W.bg.N.op mode).walk (P.seat.years I) (P.patch I) G₀ P.face i j ≫
    P.rankEntry mode G₀ G j

structure ProxyCut (P : Pulp W) (pol : P.act.Polished) (G₀ G : Face) : Prop where
  reach {I : Type} {U : UFrame I} {i : P.SeatPad U}
    (hi : (P.patch I).Fits ⊤ G₀ P.face i) :
    ∃ j : P.SeatPad U, (P.patch I).Fits ⊤ G P.face j ∧ i.tempo = j.tempo
  self (mode : Seal.Mode) {I : Type} {U : UFrame I} {i : P.SeatPad U}
    (hi : (P.patch I).Fits ⊤ G₀ P.face i) :
    P.rankProxy mode G₀ G i i = P.rankEntry mode G₀ G i
  rank (mode : Seal.Mode) {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w}
    (far : b.Far w) {i j : P.SeatPad U} (hi : (P.patch I).Fits ⊤ G₀ P.face i)
    (hj : (P.patch I).Fits ⊤ G P.face j) (le : i.tempo ≤ j.tempo) :
    P.Oriented
      ((P.seat.years I).venue U mode G₀ i.data)
      ((P.seat.years I).venue U mode G j.data)
      (P.rankProxy mode G₀ G i j)
  credit {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w}
    (far : b.Far w) {i j : P.SeatPad U} (hi : (P.patch I).Fits ⊤ G₀ P.face i)
    (hj : (P.patch I).Fits ⊤ G P.face j) (le : i.tempo ≤ j.tempo)
    {mode μ χ} (ok : P.Credited pol G mode b w j μ χ) :
    P.Credited pol G₀ mode b w i
      (fun H => μ H ∘ (P.widthEntry pol mode G₀ G H (P.terminal pol).data).obj)
      (χ ∘ (P.rankProxy mode G₀ G i j).obj)

end Pulp

structure Proxy (W : Palace S) [W.Installed] (c : Census) : Prop where
  cut {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G₀ G : Face} {j : ℕ} :
    P.Brief z G j k c → P.Thin G₀ G → P.ProxyCut P.pol G₀ G

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
