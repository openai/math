module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Latch
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.FunctorExt

/-!
# Right evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

variable {K C D : Ac.{0}} [Tensor K] [Tensor C] [Tensor D]
  {F : TFun K C} {G : TFun K D} {X Y Z : K}

namespace Latch

variable (l : Latch F G) {V W : l.cat}

theorem allowed (f : Mor V W) : ∃ g, l.rel (l.left.map f) g := f.2

def send (f : Mor V W) : Mor (G V) (G W) :=
  (l.allowed f).choose

theorem sent (f : Mor V W) : l.rel (l.left.map f) (l.send f) :=
  (l.allowed f).choose_spec

theorem send_map (f : Mor X Y) : l.send (l.inc.map f) = G.map f :=
  l.unique (l.sent _) (l.map f)

def right : TFun l.cat D where
  obj X := G X
  map := l.send
  map_aid X := l.unique (l.sent _) (l.rel_id X)
  map_seq f g := l.unique (l.sent _) (l.seq (l.sent f) (l.sent g))
  map_add f g := l.unique (l.sent _) (l.add (l.sent f) (l.sent g))
  mul X Y := G.mul X Y
  unit := G.unit
  mul_nat f g :=
    have h := l.unique (l.sent (f ⊗ₐ g)) (l.tm (l.sent f) (l.sent g))
    (G.mul_tm (l.send f) (l.send g)).symm.trans (congrArg (_ ≫ₐ ·) h.symm)
  assoc X Y Z := by
    have h := G.assoc X Y Z
    rw [← l.send_map] at h
    exact h
  braid X Y := by
    have h := G.braid X Y
    rw [← l.send_map] at h
    exact h
  lunit X := by
    have h := G.lunit X
    erw [← l.send_map] at h
    exact h
  runit X := by
    have h := G.runit X
    erw [← l.send_map] at h
    exact h

theorem inc_right : l.inc.seq l.right = G := by
  refine TFun.hext (fun _ => rfl) (fun f => heq_of_eq (l.send_map f)) (fun X Y => ?_) ?_
  · apply heq_of_eq
    apply IsoA.ext
    change (G.mul X Y).hom ≫ₐ l.right.map (aid _) = (G.mul X Y).hom
    erw [l.right.map_aid, Mor.seq_aid]
  · apply heq_of_eq
    apply IsoA.ext
    change G.unit.hom ≫ₐ l.right.map (aid _) = G.unit.hom
    erw [l.right.map_aid, Mor.seq_aid]

end Latch

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
