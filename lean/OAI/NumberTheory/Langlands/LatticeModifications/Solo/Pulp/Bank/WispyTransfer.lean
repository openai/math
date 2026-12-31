module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Gallery
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.GrantTrip

/-!
# Transfer grants from widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open Ordnance.ChartBook

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {R : Roster} {X : Wall.Shape R} {A : Ordnance X}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

open _root_.Filter XP Couture

variable [Dust.ChartKit] [W.Installed] [W.Equipped] [RankQuotients.{0}] [PyreLaw]
  [BookLaw] [SealLaw] [Price.InitialAPI]
  {P : Pulp W} {pol : P.act.Polished}
  {g : Face} {o : P.seat.Opals} {a : ℚ}

theorem Bank.receive_grant
    {c z : Seal.Mode} {d : Dial X g} (p : P.Bank pol g c (A.alcove d))
    (h : P.Duty pol)
    (path : P.Gallery pol g o a)
    {T : Tariff} {adm : Palm.Tickets A d}
    (endpt : ∀ᶠ w in atTop,
      Palm.Grant c (p.localWidth w) (P.pod pol g o a w z) T adm)
    (ne : g.Nonempty)
    {b : U.Branch V} {w : J → ℝ} (far : b.Far w)
    {i : P.SeatPad U} (hi : (P.patch I).Fits ⊤ g P.face i) :
    Palm.Grant c (p.receive b w i)
      ((P.seat.lights o I).gadget U g a i.data z) T adm :=
  Palm.trip_grant_back (path.trip h far ne hi c z) (far.lim.eventually endpt)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
