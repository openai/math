module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement

/-!
# Office: where an edict is read

Three kinds of edicts issued by an office:

* motions: fee endorsed
* shots: wage paid
* apart (relief) cubes: separated

Describes the edict's approval by an office; e.g. checked when the edict
isn't simply all that this office issues. Besides approval, the
evaluation will need laws, notably bare preservation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac

variable {I D ι : Type}

structure Office (M : Machine I) (D : Type) extends Viewer M where
  duo : Duplex lamp D

variable {M : Machine I} {n : ℕ}

@[instance_reducible]
def Batch.text (M : Machine I) (A : I → Tokens) : Batch M.N :=
  .word A fun _ => tUnit _

namespace Office
variable [AddCommGroup D] (o : Office M D) (s : Station I) (scopeY : Range I)

abbrev endorsed (h : Heading D ι) :=
  Endorsed (n := n) s scopeY o.toViewer o.duo h

/-- A shot licensed by the office. Tested on marked words. -/
structure Pays (k : Bool) (p : Sheet M.N D) (f : Shot M p.box) : Prop where
  nonneg : 0 ≤ p.tag.width
  raises : o.duo.Raises p.tag.width p.tag.yaw
  pay {x a} : o.duo.zone x a →
    ∀ A m, Mark s x A m → scopeY A → Fits s A m p.box.use →
      let g := f.wl (.text M A)
      ∀ b r t, Receipts.Valid s.U r → Receipts.Valid s.U t →
        Ble s o.lamp m
          (fun i => (o.map g i).push ((o.duo.cut a b).claim r i))
          ((o.duo.cut (a+p.tag.yaw) (b||k)).claim t)

/-- Separation test for relief cubes. -/
structure Separates (h : Heading D ι) (d : Fin n → D) : Prop where
  eff : ∀ j, h.eff (d j)
  sep {x a} : (∀ w, h.live x (a+wane d w)) →
    ∀ A m, OrdMark s x A m → scopeY A →
      ∀ k, Small s o.lamp m (fun i =>
        gap (fun _ => (o.lamp i).eval (M.V i (A i))) (fun _ _ _ => aid _)
          (fun w => (o.duo.hi (a+wane d w)).cut i (A i))
          (fun w => (o.duo.lo (a+wane d w)).cut i (A i)) k)

/-- Issues all the office can. -/
@[instance_reducible]
def orders (h : Heading D ι) : Orders M D where
  motion := o.endorsed s scopeY h
  fired := o.Pays s scopeY
  apart := o.Separates s scopeY h

/-- Approves all orders. -/
structure Approves (h : Heading D ι) (r : Orders M D) : Prop where
  motion {n : ℕ} (fee) (q : Motion M n) :
    r.motion fee q → o.endorsed s scopeY h fee q
  fired (k p f) : Parcel M s (fun _ => Set.univ) p → r.fired k p f → o.Pays s scopeY k p f
  apart {n : ℕ} (d : Fin n → D) : r.apart d → o.Separates s scopeY h d

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
