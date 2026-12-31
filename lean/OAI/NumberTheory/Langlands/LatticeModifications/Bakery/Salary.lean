module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Ledger.Heading
public import OAI.NumberTheory.Langlands.LatticeModifications.CounterLedger

/-!
# Annual wage criterion for a unary counter

In this application of recipes, a yearly salary stands behind the
plates for *all* effective fees at positive widths. The counter
controls which yaw-price labels are live.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

open Wall Lab

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}

/-- Revenue in the given office lens and counter. -/
structure Salary (s : Station I) (v : Viewer M) (Q : Counter S s.F) where
  σ : Type
  orchard : Orchard σ
  q : Annual s v.lamp orchard Unit
  price : orchard.Prices Q

namespace Salary

variable {s : Station I} {v : Viewer M} {Q : Counter S s.F} (a : Salary s v Q)

/-- One uncharged slot, annual covers every width and fee;
all self-squeezed at valid prices. -/
structure Valid : Prop where
  mild : Mild s
  one : s.F.HasOneSlot
  healthy : Q.Healthy
  align (u) : a.q.shape (u,0) = a.price.pigment u
  tiler : a.price.Tiler
  mix : a.orchard.native.Mixable
  ready : a.q.Ready
  whole : a.q.Whole
  squeezed : a.q.Squeezed

def fee : Q.Yaw →+ a.orchard.Fee :=
  a.price.read.toAddMonoidHom.comp
    (Q.costs.cost.toAddMonoidHom.comp qr.toAddMonoidHom)

def recipe : Recipe a.q Q.Yaw where
  aperture := 0
  fee := a.fee
  zone := Q.ledger.heading.bright s.F

def bill : Bill a.recipe Q where
  price := a.price
  label := Q.costs.pair.toAddMonoidHom.comp
    ((AddMonoidHom.id _).prodMap qr.toAddMonoidHom)
  debit d := d.val

def office := a.recipe.office

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
