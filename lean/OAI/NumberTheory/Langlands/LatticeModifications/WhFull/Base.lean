module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Saves
public import OAI.NumberTheory.Langlands.ULPlan.Sub

/-!
# Receipts and positive readings, raw definitions at a Port

See also `Oriel.Ok`, `Oriel.mark`. The test sheets and seed graph
do not occur here. A positive reading is a condition on two arrows:
an evaluation and a framing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)

open scoped Ac

abbrev RollSheet := Sheet P.M.N Idle

abbrev station := P.m.station P.U P.F

abbrev Fee := Plate P.v.lamp

abbrev step := Heart.plan P.U (fun i => (P.x i).lamp.H)

abbrev deposit (S : RollSheet P) := P.bill.reader.obj S

/-- Bounded costs and an actual receipt for this sheet. -/
structure Ticket (S : RollSheet P) where
  ok : (step P).ok (P.v.obj S.box)
  r : Receipts P.M S.box
  valid : r.Valid P.U

namespace Ticket

variable {P} {S : RollSheet P} (u : Ticket P S)

abbrev vault : P.heart.C := (step P).obj _ u.ok

def bridge : deposit P S ≅ u.vault :=
  let i := (step P).totalIso _ u.ok
  ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩

abbrev wage (Q : Fee P) : Sb u.vault := (step P).sub _ (Q.claim u.r)

end Ticket

/-- Reading by an evaluation with an identification at the positive target.

`f` is what one sees of the station arrow.
`frame` points into the deposited reading of the stamped sheet S.
Through that framing the arrow should be the inclusion of the wage.
-/
def Shows (Y : Mint P.heart) (S : RollSheet P) (Q : Fee P) (u : Ticket P S)
    {A B : Y.metal.C.Obj} (f : A ⟶ B) (frame : B ⟶ Y.up.obj (deposit P S)) : Prop :=
  Oriel.Same (f ≫ frame ≫ Y.up.map u.bridge.hom) (Y.up.map (u.wage Q).incl)

/-- Comparison of wages as actual subobjects in the length-bounded vaults. -/
def Loyal (S S' : RollSheet P) (i : deposit P S ≅ deposit P S')
    (Q : Fee P) (u : Ticket P S) (v : Ticket P S') : Prop :=
  Mor.push (u.bridge.inv ≫ i.hom ≫ v.bridge.hom) (u.wage Q) = v.wage Q

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
