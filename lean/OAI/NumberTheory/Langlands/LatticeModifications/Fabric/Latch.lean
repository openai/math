module

public import OAI.NumberTheory.Langlands.ImageTensor
public import OAI.NumberTheory.Langlands.WideA.TensorWide

/-!
# Functional tensor relations and the category of latched arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

variable {K C D : Ac.{0}} [Tensor K] [Tensor C] [Tensor D]
  {F : TFun K C} {G : TFun K D} {X Y Z : K}

structure Latch (F : TFun K C) (G : TFun K D) where
  rel {X Y : K} : Mor (F X) (F Y) → Mor (G X) (G Y) → Prop
  unique {X Y : K} {f : Mor (F X) (F Y)} {p q} : rel f p → rel f q → p = q
  map {X Y : K} (f : Mor X Y) : rel (F.map f) (G.map f)
  seq {X Y Z : K} {f : Mor (F X) (F Y)} {g : Mor (F Y) (F Z)} {p q} :
    rel f p → rel g q → rel (f ≫ₐ g) (p ≫ₐ q)
  add {X Y : K} {f g : Mor (F X) (F Y)} {p q} : rel f p → rel g q → rel (f + g) (p + q)
  neg {X Y : K} {f : Mor (F X) (F Y)} {p} : rel f p → rel (-f) (-p)
  tm {X Y X' Y' : K} {f : Mor (F X) (F X')} {g : Mor (F Y) (F Y')} {p q} :
    rel f p → rel g q → rel (F.tm f g) (G.tm p q)

namespace Latch

variable (l : Latch F G)

def allows (f : Mor (F X) (F Y)) : Prop :=
  ∃ p, l.rel f p

theorem allows_map (f : Mor X Y) : l.allows (F.map f) :=
  ⟨_, l.map f⟩

theorem rel_zero (X Y : K) : l.rel (0 : Mor (F X) (F Y)) 0 := by
  simpa using l.map (0 : Mor X Y)

theorem rel_id (X : K) : l.rel (aid (F X)) (aid _) := by
  simpa using l.map (aid X)

def wide : WideA F.toAF.Image where
  allows := l.allows
  zero X Y := ⟨_, l.rel_zero X Y⟩
  neg := by rintro _ _ _ ⟨_,h⟩; exact ⟨_, l.neg h⟩
  add := by rintro _ _ _ _ ⟨_,h⟩ ⟨_,i⟩; exact ⟨_, l.add h i⟩
  id X := ⟨_, l.rel_id X⟩
  seq := by rintro _ _ _ _ _ ⟨_,h⟩ ⟨_,i⟩; exact ⟨_, l.seq h i⟩
  fst _ _ := l.allows_map bip.fst
  snd _ _ := l.allows_map bip.snd
  inl _ _ := l.allows_map bip.inl
  inr _ _ := l.allows_map bip.inr

theorem closed :
    letI := F.imageTensor
    l.wide.TensorClosed := by
  let := F.imageTensor
  constructor
  · rintro _ _ _ _ _ _ ⟨_,h⟩ ⟨_,i⟩
    exact ⟨_, l.tm h i⟩
  all_goals intros; exact ⟨l.allows_map _, l.allows_map _⟩

def cat : Ac.{0} :=
  l.wide.cat

instance : Tensor l.cat :=
  letI := F.imageTensor
  haveI := l.closed
  inferInstanceAs (Tensor l.wide.cat)

def left : TFun l.cat C where
  obj X := F X
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul X Y := F.mul X Y
  mul_nat f g := (F.mul_tm f.1 g.1).symm
  assoc X Y Z := F.assoc X Y Z
  braid X Y := F.braid X Y
  unit := F.unit
  lunit X := F.lunit X
  runit X := F.runit X

theorem faithful : l.left.toAF.Faithful := fun _ _ _ _ h => Subtype.ext h

def inc : TFun K l.cat :=
  letI := F.imageTensor
  {
    toAF := l.wide.lift F.toAF.toImage (fun _ _ f => l.allows_map f)
    mul := fun _ _ => .refl _
    unit := .refl _
    mul_nat := fun f g => l.faithful (F.toImageT.mul_nat f g)
    assoc := fun X Y Z => l.faithful (F.toImageT.assoc X Y Z)
    braid := fun X Y => l.faithful (F.toImageT.braid X Y)
    lunit := fun X => l.faithful (F.toImageT.lunit X)
    runit := fun X => l.faithful (F.toImageT.runit X)
  }

def arrow {f : Mor (F X) (F Y)} (h : l.allows f) : Mor (l.inc X) (l.inc Y) :=
  ⟨f,h⟩

end Latch

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
