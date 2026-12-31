module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Crew
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.FromInk
import OAI.NumberTheory.Langlands.BookUtil

/-!
# Fare receipts alongside Credited
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open _root_.Filter _root_.Topology _root_.CategoryTheory
set_option autoImplicit false

variable {I ι : Type} {L : Lab ι}
  {A : Venue L} (U : UFrame I) (B : I → Venue L)

/-- Transport fare receipt. `read` holds even on closed-tube parameters;
in particular this means recall of mass (fare coordinate m).
Use `Crew` and Book Law for representation, staffing of mixture etc. -/
structure Vertical (F : A.C ⟶ (mix U B).C) (v : ℝ) : Prop where
  src : A.Staffed
  crew : Crew U B
  pass : A.Passport (mix U B) (.id _) v F
  read {z} (hz : z ∈ L.ctube) {Z} {x}
    (e : (Catalog.family U B).bup.ob x ≅ F.h.obj Z) :
    Tendsto (fun i => (B i).P.fare z (x.1 i)) U.f
      (𝓝 (v • A.P.fare z Z))

theorem Vertical.of [BookLaw] {F : A.C ⟶ (mix U B).C} {v : ℝ}
    (a : A.Staffed) (b : Crew U B) (p : A.Passport (mix U B) (.id _) v F) :
    Vertical U B F v := by
  refine ⟨a,b,p,?_⟩
  intro z hz Z x e
  rw [← (p.quotes hz).fare, ← (mix U B).P.fare_iso _ e]
  exact (b.stock.inPrint.fare hz x).congr fun _ => Catalog.bid_family ..

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  (W : Palace S) [W.Installed]

/-- Unary vertical specialization criterion.
Alongside `Credited`, same arrow and terminal family. -/
structure Vertical (c : Census) : Prop where
  receipt {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ} (E : P.Brief z G j k c)
    (mode : Seal.Mode) {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w}
    (far : b.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i) :
    Venue.Vertical V (fun t => P.window P.pol G mode (w t))
      (A := (bareDepot W.bg.N.op mode).hub (P.seat.years I) G i)
      (P.direct P.pol _ G b w i) P.vol

theorem Vertical.of [BookLaw] [Desk W] [Theme.GrowLaw] [CableKit] [BareLaw]
    (c : Census) : Vertical W c := by
  constructor
  intro P g z d k G j E mode _ _ _ _ _ _ far _ fit
  have shot := (E.viable.duty.finale far).shot E.ne fit
  rw [← E.toll]
  exact Venue.Vertical.of _ _ (shot.ink_src (bareLaw _ mode)) (shot.ink_crew (bareLaw ..))
    (shot.direct_passport (bareLaw ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
