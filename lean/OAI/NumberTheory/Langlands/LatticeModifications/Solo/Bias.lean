module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.Credited
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Entry to the richer palette

* Earn at every width; at rank when activated.
* Pointwise, the promotion of the wider salary via direct also earns
  for the narrower (upon pulling the width wages back).
* If the narrower palette supplies even one vector with the same
  panels as some positive vector on the wider, this entry is
  admissible (at any pallet price, for bare).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory Wall
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

namespace Pulp

structure Oriented (P : Pulp W) {G₀ G : Face} (x : Lab.Venue G₀.cone) (y : Lab.Venue G.cone)
    (e : x.C ⟶ y.C) : Prop where
  left : x.Staffed
  right : y.Staffed
  passport : x.Passport y (G₀.route G) 1 e
  admits : y.P.Admits G₀.cone (G₀.route G)
  nominal : y.P.Nominal (P.panels G)


lemma Oriented.redeems {P : Pulp W} {G₀ G : Face} {x : Lab.Venue G₀.cone}
    {y : Lab.Venue G.cone} {e}
    (h : P.Oriented x y e) (sub : G₀ ⊆ G)
    {z w} (hz : G₀.cone.Pos z) (hw : G.cone.Pos w)
    (eq : P.panels G₀ z = P.panels G w) :
    y.P.Redeems (G₀.route G (ic z)) (ic w) := by
  have mz : ic z ∈ G₀.cone.tube := by rwa [mem_tube, im_ic]
  have mw : ic w ∈ G.cone.tube := by rwa [mem_tube, im_ic]
  refine Chart.Quiet.redeems ?_ h.right.bench
    (h.admits.safe.maps_closed (G₀.cone.tube_subset_ctube mz)) mw
  have : G₀.route G (ic z) = ic (G₀.extendTo G z) := by
    rw [Face.route_apply]
    change G₀.extendTo G (Complex.I • rc z) = _
    rw [map_smul, Face.extendTo_rc]
    rfl
  rw [this, ← map_sub]
  exact Chart.Quiet.ic_of_silent (h.nominal (by rw [map_sub, panels_extendTo P sub, eq, sub_self]))

end Pulp

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

namespace Pulp

structure Cutting (P : Pulp W) (pol : P.act.Polished) (G₀ G : Face) : Prop where
  width (mode : Seal.Mode) {H} (h : 1 ≤ H) {e : Deck frame} {m} (act : P.ActDeck G e m (fun _ => H)) :
    P.Oriented
      (((P.film pol).years (fun _ => H)).venue frame mode G₀ m)
      (((P.film pol).years (fun _ => H)).venue frame mode G m)
      (P.widthEntry pol mode G₀ G H m)
  rank (mode : Seal.Mode) {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w}
      (far : b.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i) :
    P.Oriented
      ((P.seat.years I).venue U mode G₀ i.data)
      ((P.seat.years I).venue U mode G i.data)
      (P.rankEntry mode G₀ G i)
  credit {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w}
      (far : b.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i)
      {mode μ χ} (ok : P.Credited pol G mode b w i μ χ) :
    P.Credited pol G₀ mode b w i
      (fun H => μ H ∘ (P.widthEntry pol mode G₀ G H (P.terminal pol).data).obj)
      (χ ∘ (P.rankEntry mode G₀ G i).obj)

end Pulp

structure Bias (W : Palace S) [W.Installed] (c : Census) : Prop where
  cut {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G₀ G : Face} {j : ℕ} :
    P.Brief z G j k c → P.Thin G₀ G → P.Cutting P.pol G₀ G
  width_id {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ} (E : P.Brief z G j k c)
    (mode) {H} (h : 1 ≤ H) {e : Deck frame} {m} (act : P.ActDeck G e m (fun _ => H)) :
    P.widthEntry P.pol mode G G H m = 𝟙 _
  rank_id {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ} (E : P.Brief z G j k c)
    (mode) {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w}
    (far : b.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i) :
    P.rankEntry mode G G i = 𝟙 _

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
