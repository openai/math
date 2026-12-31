module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Envelope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Prices
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Daybreak

/-!
# Appointment

Calendar and price criteria per pick. Salary at drifting aperture,
covering the chamber. In addition to annual economics, ask
for separate protection/use evidence on the Wheel (squeeze) and
enough power of the period reaching the plates, pointwise in outer
index.

The slope of efficacy through prices is given by a chamber Orchard
with width pigment; activating increment also uses drifting aperture
group. Annual wages are tested on `wide` station (larger pad).
Supply no global squeeze witnesses on the varying family:
only each Wheel layer, where one works without the small cell areas.
Pay agreements are literal at label fees (not asking literal agreements
between different appointments outside those quotations).

See separate requirements for wage earners/witnesses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Wall Pillar Lab Filter

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

/-- Candidate appointment per pick. -/
structure Month (P : v.Envelope L) (k : v.Pick) where
  σ : Type
  O : Orchard σ
  price : O.Prices v.m.Q
  q : Annual v.wide (P.lamp k) O v.turret.Aperture

namespace Month
variable (a : Month P k)

/-- Annual fee at a vertical label. -/
def fee : v.m.Q.Yaw →+ a.O.Fee where
  toFun f := a.price.read (v.m.Q.costs.cost (qr f))
  map_zero' := by rw [map_zero, map_zero, map_zero]
  map_add' _ _ := by rw [map_add, map_add, map_add]

def high (j : v.turret.Aperture) (f : v.m.Q.Yaw) := a.q.plate j (a.fee f)

def low (j : v.turret.Aperture) (f : v.m.Q.Yaw) := a.q.lo j (a.fee f)

/-- Conditions on a candidate appointment.

Deepness cost is total (raw length in the sense of annual payment),
but number of powers need only depend on outer index and there is no
bound on this dependence. -/
structure Valid : Prop where
  /-- Geometry on this mount. -/
  tiler : a.price.Tiler
  mix : a.O.native.Mixable
  shape (u : v.F → ℝ) (j) :
    a.q.shape (u,j) = a.price.pigment (v.m.nominal (u, Drift.limitHom _ j))
  active (j) : a.q.active j ↔ 0 < Drift.limitHom _ j
  wide {w : Wing v.F → ℝ} : v.m.Room w → a.O.wide (a.price.pigment w)
  /-- Agrees on prices; effective aperture increments are antitone. -/
  high (j f) : a.high j f = P.cut k j f false
  low (j f) : a.low j f = P.cut k j f true
  anti {x d e} :
    v.m.zone x d → v.m.zone x e → v.head.relax d e →
    ∀ c, OrdLE v.st x ((P.office k).duo.cut d c) ((P.office k).duo.cut e c)
  /-- Year earnings/economics. -/
  ready : a.q.Ready
  deep (j b) : a.q.active j → a.O.Valid b →
    ∃ n : v.turret.T → ℕ, ∀ A m, a.q.Post j A m →
      a.q.Goes A m (blanket _ (n ∘ Prod.fst)) (a.q.plate j b)
  /-- Inside the datedness. -/
  layer (j b) : a.q.active j → a.O.Valid b →
    ∀ x y, ∀ᶠ t in v.U.f,
      let Q := P.layer (k:=k) (a.q.plate j b) t
      Squeeze v.wheel x y Q Q

end Month

/-- Appointment selecting a month for each pick. -/
structure Appointment (P : v.Envelope L) where
  month (k : v.Pick) : Month P k

/-- Background conditions on Wheel and Appointment. -/
structure Appointment.Valid (a : Appointment P) (n : ℕ) : Prop where
  mount : v.m.Good
  pad : 1 ≤ v.wheel.pad
  ahead : 0 < v.wheel.batch
  early : ∃ l, Daybreak v.wheel.U v.wheel.K v.F l
  basic : v.wharf.Basic
  aboard : Aboard v.wheel L
  budget : P.bounded
  month (k : v.Pick) : (a.month k).Valid
  dim (k : v.Pick) : (a.month k).O.dim ≤ n

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
