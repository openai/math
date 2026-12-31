module

public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Wide additive subcategories

Restrict the arrows, keeping objects and the chosen zero and binary biproducts.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

structure WideA (C : Ac) where
  allows {X Y : C} : Mor X Y → Prop
  zero (X Y : C) : allows (0 : Mor X Y)
  neg : ∀ ⦃X Y⦄ ⦃f : Mor X Y⦄, allows f → allows (-f)
  add : ∀ ⦃X Y⦄ ⦃f g : Mor X Y⦄, allows f → allows g → allows (f + g)
  id (X : C) : allows (aid X)
  seq : ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, allows f → allows g → allows (f ≫ₐ g)
  fst (X Y : C) : allows (bip.fst : Mor (bip X Y) X)
  snd (X Y : C) : allows (bip.snd : Mor (bip X Y) Y)
  inl (X Y : C) : allows (bip.inl : Mor X (bip X Y))
  inr (X Y : C) : allows (bip.inr : Mor Y (bip X Y))

namespace WideA

variable {C : Ac} (W : WideA C)

def subgroup (X Y : C) : AddSubgroup (Mor X Y) where
  carrier := {f | W.allows f}
  zero_mem' := W.zero ..
  add_mem' := fun h => W.add h
  neg_mem' := fun h => W.neg h

def cat : Ac where
  Carrier := C
  Hom X Y := W.subgroup X Y
  id X := ⟨aid X, W.id X⟩
  seq f g := ⟨f.val ≫ₐ g.val, W.seq f.property g.property⟩
  id_seq f := Subtype.ext (Mor.aid_seq f.val)
  seq_id f := Subtype.ext (Mor.seq_aid f.val)
  seq_assoc f g h := Subtype.ext (Mor.seq_assoc f.val g.val h.val)
  add_seq f f' g := Subtype.ext (Mor.add_seq f.val f'.val g.val)
  seq_add f g g' := Subtype.ext (Mor.seq_add f.val g.val g'.val)
  zero := 0
  id_zero := Subtype.ext (Mor.aid_zero C)
  plus := bip
  fst := ⟨bip.fst, W.fst ..⟩
  snd := ⟨bip.snd, W.snd ..⟩
  inl := ⟨bip.inl, W.inl ..⟩
  inr := ⟨bip.inr, W.inr ..⟩
  inl_fst X Y := Subtype.ext (bip.inl_fst X Y)
  inl_snd X Y := Subtype.ext (bip.inl_snd X Y)
  inr_fst X Y := Subtype.ext (bip.inr_fst X Y)
  inr_snd X Y := Subtype.ext (bip.inr_snd X Y)
  total X Y := Subtype.ext (bip.total X Y)

/-- Inclusion. -/
def incl : AF W.cat C where
  obj X := X
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem faithful : W.incl.Faithful := fun _ _ _ _ h => Subtype.ext h

/-- Copy of X in the restricted category. -/
def of (X : C) : W.cat := X

theorem allows_incl {X Y : W.cat} (f : Mor X Y) : W.allows (W.incl.map f) := f.2

def arrow {X Y : C} {f : Mor X Y} (h : W.allows f) : Mor (W.of X) (W.of Y) := ⟨f, h⟩

def iso {X Y : W.cat} (e : IsoA (W.incl X) (W.incl Y))
    (h : W.allows e.hom ∧ W.allows e.inv) : IsoA X Y :=
  ⟨⟨_, h.1⟩, ⟨_, h.2⟩, W.faithful e.hom_inv, W.faithful e.inv_hom⟩

/-- Lift a functor whose image lies in the subcategory. -/
def lift {D : Ac} (F : AF D C) (h : ∀ ⦃X Y⦄ (f : Mor X Y), W.allows (F.map f)) : AF D W.cat where
  obj X := W.of (F X)
  map f := W.arrow (h f)
  map_aid X := W.faithful (F.map_aid X)
  map_seq f g := W.faithful (F.map_seq f g)
  map_add f g := W.faithful (F.map_add f g)

end WideA
end OAI.NumberTheory.Langlands
