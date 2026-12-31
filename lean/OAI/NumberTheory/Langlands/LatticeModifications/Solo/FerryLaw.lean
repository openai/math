module

public import OAI.NumberTheory.Langlands.UFrame.Branch.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Globe
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Terminal
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Lease

/-!
# Ferrying terminal fees to rank
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter
open Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair Illum DG

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Through at given cost bound. -/
structure FeeBudget {ι : Type} {L : Lab ι} (A : Lab.Venue L) (z : ι → ℂ)
    (χ : A.C.Obj → ℂ) (r : ℝ) : Prop where
  isCharge : IsCharge (C := A.C.triCat) χ
  funds : A.Funds z r χ

namespace Pulp

variable (P : Pulp W) (pol : P.act.Polished) {c : Seal.Mode}
    (t : P.Tariff pol c) (G : Face)

def PayCap (z : G → ℂ) (L : ℝ) : Prop :=
  ∀ {H : ℝ}, 1 ≤ H →
    FeeBudget ((P.film pol).terminal (bareDepot _ c) G P.face P.t H) z
      (t.fee G P.face P.t H) L

def PayRibbon : Prop :=
  ∀ {H : ℝ}, 1 ≤ H → t.Ribbons (N := W.B.R.N.op) (.id _) G P.face P.t H

abbrev payStar := W.hall.globe P.seat.dress

/-- Input width fee budget, before multiplication by toll. -/
structure MayTake (z : G → ℂ) (L : ℝ) : Prop where
  tube : z ∈ (orth G).tube
  pos : 0 < L
  cap : P.PayCap pol t G z (L / P.toll G)

/-- Salary or faster salary. -/
structure Windward [Db.Law] (i : P.SeatPad U) (ξ : (P.payStar.bare U G i.data c).C → ℂ) : Prop where
  admits (x : StarFinder P.payStar U G i.data c)
      {e : Spool P.payStar U} (k : Mount e x.focus)
      {z} (hz : z ∈ (orth G).tube) :
    Calibration.Admits (k.invite P.seat.dress.m.wire) ((P.payStar.bare U G i.data c).venue.P.price z) ξ
  cap {z L} (h : P.MayTake pol t G z L) (X) :
    ‖ξ X‖ ≤ L * ((P.payStar.bare U G i.data c).venue.P.price z).mass X

/-- Wind at our back.
Uniform acceleration certificate, without HC. -/
structure Crossing [Db.Law] (b : U.Branch V) (w : J → ℝ) (i : P.SeatPad U)
    (ψ : I → (P.payStar.bare U G i.data c).C → ℂ) : Prop where
  bright : P.payStar.Bright
  greeting : Greeting (f := P.payStar) P.seat.dress.m.wire
  lengths : AllLengths W.B.R.N.op
  ring : Loop.Ringing U P.seat.year P.seat.buttons P.degree P.ask G P.face
  beckons : Beckons (P.payStar.accel c P.ask G P.face i) ψ (P.salary pol t G b w i)
  salary : P.Windward pol t G i (P.salary pol t G b w i)
  faster (a) : P.Windward pol t G i (ψ a)
  replay : ∀ᶠ a in U.f,
    ψ a = P.salary pol t G (b.weft a) (w ∘ b.warpBase ∘ fun j => ⟨a,j⟩) i

end Pulp

/-- Salary fees transfer through terminal fee budgets.
Witness a faster family, uniform in price. -/
class Ferry (W : Palace S) : Prop where
  lease (D : Donor W) (pol : D.act.Polished) : (D.plate pol).Lease (.id W.B.R.N.op)
  budget {P : Pulp W} {pol : P.act.Polished} {c : Seal.Mode} {t : P.Tariff pol c}
    {G : Face} {I J : Type} {U : UFrame I} {V : UFrame J}
    {b : U.Branch V} {w : J → ℝ} {i : P.SeatPad U} {z} {L : ℝ} :
    P.Duty pol → G.Nonempty → b.Far w → (P.patch I).Fits ⊤ G P.face i →
    P.MayTake pol t G z L →
    FeeBudget ((bareDepot W.bg.N.op c).hub (P.seat.years I) G i)
      z (P.salary pol t G b w i) L
  cross [Db.Law] {P : Pulp W} {pol : P.act.Polished} {c : Seal.Mode} {t : P.Tariff pol c}
    {G : Face} {I J : Type} {U : UFrame I} {V : UFrame J}
    {b : U.Branch V} {w : J → ℝ} {i : P.SeatPad U} {z} {L : ℝ} [U.CI] :
    P.Duty pol → G.Nonempty → b.Far w → (P.patch I).Fits ⊤ G P.face i →
    P.seat.sys.Attained → P.PayRibbon pol t G → P.MayTake pol t G z L →
    ∃ ψ, P.Crossing pol t G b w i ψ

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
