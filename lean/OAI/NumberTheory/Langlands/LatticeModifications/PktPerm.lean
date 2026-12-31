module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw

/-!
# Passive reindexing

A ribbon shifts a packet's indices bijectively and carries
passive isomorphisms of auxiliaries at matching grade.
In particular packet reassociators and braids.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z : N} {g h k : G}
variable {x y z : Atom N G} {p q r : Pkt N G}

structure PktPerm (p q : Pkt N G) where
  reindex : p.idx ≃ q.idx
  degree i : (p.term i).g = (q.term (reindex i)).g
  iso i : IsoA (p.term i).aux (q.term (reindex i)).aux

namespace PktPerm

@[instance_reducible]
def refl (p : Pkt N G) : PktPerm p p where
  reindex := .refl _
  degree _ := rfl
  iso _ := .refl _

@[instance_reducible]
def assoc (p q r : Pkt N G) :
    PktPerm ((p.mul q).mul r) (p.mul (q.mul r)) where
  reindex := {
    toFun := fun ((i,j),k) => (i,j,k)
    invFun := fun (i,j,k) => ((i,j),k)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  degree _ := add_assoc _ _ _
  iso _ := tAssoc _ _ _

@[instance_reducible]
def braid (p q : Pkt N G) :
    PktPerm (p.mul q) (q.mul p) where
  reindex := {
    toFun := fun (i,j) => (j,i)
    invFun := fun (i,j) => (j,i)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  degree _ := add_comm _ _
  iso _ := tBraid _ _

@[instance_reducible]
def left (p : Pkt N G) :
    PktPerm ((Pkt.unit N G).mul p) p where
  reindex := {
    toFun := fun (_,i) => i
    invFun := fun i => ((),i)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  degree _ := zero_add _
  iso _ := tLUnit _

@[instance_reducible]
def right (p : Pkt N G) :
    PktPerm (p.mul (Pkt.unit N G)) p where
  reindex := {
    toFun := fun (i,_) => i
    invFun := fun i => (i,())
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  degree _ := add_zero _
  iso _ := tRUnit _

variable (d : PktPerm p q)

variable (R A)

def forth (i) : Ent R A (p.term i) (q.term (d.reindex i)) :=
  .ofEq _ _ (d.degree i) (F.map (d.iso i).hom)

def back (i) : Ent R A (q.term (d.reindex i)) (p.term i) :=
  .ofEq _ _ (d.degree i).symm (F.map (d.iso i).inv)

def hom : Mat R A p q :=
  .rows d.reindex (d.forth R A)

def inv : Mat R A q p :=
  .cols d.reindex (d.back R A)

end PktPerm

end OAI.NumberTheory.Langlands.LatticeModifications
