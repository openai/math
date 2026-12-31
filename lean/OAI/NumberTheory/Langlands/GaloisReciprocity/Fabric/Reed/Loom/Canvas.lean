module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Fire
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.MarkCharge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.SpatterOcc

/-!
# The paired surface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (l : L.base.Lenses)

@[instance_reducible]
def canvas : Surface c.sky S :=
  { L.base with
    lens := l
    board := field c b
    cost := L.toll
    reduce := L.reduce
    resp := L.fire }

@[instance_reducible]
def folio : Deck (c.seat A) b (L.canvas l) :=
  fun s => ⟨(L.deck s).read⟩

theorem folio_good : (L.folio l).Good :=
  fun s => by cases L.good s; constructor <;> assumption

theorem slotLaw : (L.canvas l).SlotLaw :=
  { L.law with
    board_rank := rfl
    board_indep h := spot_indep c b h
    cost_total _ := rfl
    crop_reduce m := Beam.ext (L.crop_spatter m)
    occ_reduce X _ d := L.occ_spatter X d
    occ_indep_reduce h := L.occ_mix h
    rk_reduce X _ d := L.rk_spatter X d
    charges_reduce s _ := L.charges s }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
