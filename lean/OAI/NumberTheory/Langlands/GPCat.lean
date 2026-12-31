module

public import OAI.NumberTheory.Langlands.GP
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# The additive category with arrows detected by good predicates

For a goodness condition `P` on families of subobjects of `F i X`,
we extend the morphisms of the indexing category: a morphism in `P.cat`
is a family with good graphs.
-/

@[expose] public section

/-! ## Auxiliary: Like `Serre.Data.cat` but objects not defeq -/

namespace OAI.NumberTheory.Langlands.Serre.Data

variable {C : Ac} (d : Data C)

structure Tagged (d : Data C) where
  val : C

@[instance_reducible] def boxed : Ac where
  Carrier := d.Tagged
  Hom X Y := d.Hom X.val Y.val
  id X := d.map (aid X.val)
  seq f := d.seq f
  id_seq f := d.id_seq f
  seq_id f := d.seq_id f
  seq_assoc f g h := d.seq_assoc f g h
  add_seq f f' g := d.add_seq f f' g
  seq_add f g g' := d.seq_add f g g'
  zero := ⟨0⟩
  id_zero := d.cat.id_zero
  plus X Y := ⟨bip X.val Y.val⟩
  fst := d.map bip.fst
  snd := d.map bip.snd
  inl := d.map bip.inl
  inr := d.map bip.inr
  inl_fst X Y := d.cat.inl_fst X.val Y.val
  inl_snd X Y := d.cat.inl_snd X.val Y.val
  inr_fst X Y := d.cat.inr_fst X.val Y.val
  inr_snd X Y := d.cat.inr_snd X.val Y.val
  total X Y := d.cat.total X.val Y.val

@[instance_reducible] def box : AF C d.boxed where
  obj X := ⟨X⟩
  map := d.map
  map_seq := d.map_seq
  map_add := d.map_add
  map_aid _ := rfl

@[instance_reducible] def unbox (X : d.boxed) : C := X.1

end OAI.NumberTheory.Langlands.Serre.Data

/-! ## Category detected by good predicates -/

namespace OAI.NumberTheory.Langlands.GP

open scoped Ac

universe u

variable {C : Ac.{u}} {I : Type} {B : I → Ac.{u}}
variable [∀ i, Abel (B i)] {F : ∀ i, AF C (B i)} (P : GP F)

def arrows (X Y : C) : AddSubgroup (∀ i, Mor (F i X) (F i Y)) where
  carrier := {f | P.Arrow f}
  zero_mem' := P.zero X Y
  add_mem' := fun hf hg => P.add hf hg
  neg_mem' := P.neg

def data : Serre.Data C where
  Hom X Y := P.arrows X Y
  seq f g := ⟨_, P.seq f.property g.property⟩
  map f := ⟨_, P.map f⟩
  map_seq f g := Subtype.ext (funext fun i => (F i).map_seq f g)
  map_add f g := Subtype.ext (funext fun i => (F i).map_add f g)
  id_seq {X Y} f := Subtype.ext (funext fun i => show (F i).map (aid X) ≫ₐ _ = _ by simp)
  seq_id {X Y} f := Subtype.ext (funext fun i => show _ ≫ₐ (F i).map (aid Y) = _ by simp)
  seq_assoc _ _ _ := Subtype.ext (funext fun _ => Mor.seq_assoc ..)
  add_seq _ _ _ := Subtype.ext (funext fun _ => Mor.add_seq ..)
  seq_add _ _ _ := Subtype.ext (funext fun _ => Mor.seq_add ..)

/-- The category of good arrows. -/
@[instance_reducible] def cat : Ac := P.data.boxed

/-- Inclusion. -/
@[instance_reducible] def inc : AF C P.cat := P.data.box

@[instance_reducible] def base (X : P.cat) : C := P.data.unbox X

/-- Evaluation. -/
@[instance_reducible] def eval (i : I) : AF P.cat (B i) where
  obj X := F i (P.base X)
  map f := f.1 i
  map_aid _ := (F i).map_aid _
  map_seq _ _ := rfl
  map_add _ _ := rfl

@[simp] theorem eval_inc (i : I) (X : C) :
    P.eval i (P.inc X) = F i X := rfl

@[simp] theorem eval_map_inc (i : I) {X Y : C} (f : Mor X Y) :
    (P.eval i).map (P.inc.map f) = (F i).map f := rfl

theorem arrow {X Y : C} (f : Mor (P.inc X) (P.inc Y)) :
    P.Arrow (X := X) (Y := Y) fun i => (P.eval i).map f := f.2

def ofArrow {X Y : C} (f) (h : P.Arrow (X := X) (Y := Y) f) :
    Mor (P.inc X) (P.inc Y) := ⟨f, h⟩

@[simp] theorem eval_ofArrow {X Y : C} (f) (h : P.Arrow (X := X) (Y := Y) f) (i : I) :
    (P.eval i).map (P.ofArrow f h) = f i := rfl

theorem mor_ext {X Y : P.cat} {f g : Mor X Y}
    (h : ∀ i, (P.eval i).map f = (P.eval i).map g) : f = g :=
  Subtype.ext (funext h)

theorem reflects {X Y : P.cat} (f : Mor X Y)
    (h : ∀ i, ((P.eval i).map f).IsIso) : f.IsIso := by
  let e (i) := (h i).iso
  let g : Mor Y X := P.ofArrow (X := P.base Y) (Y := P.base X) _
    (P.inv e (P.arrow (X := P.base X) (Y := P.base Y) f))
  refine ⟨g, P.mor_ext fun i => ?_, P.mor_ext fun i => ?_⟩
  · rw [AF.map_seq, AF.map_aid]
    exact (e i).hom_inv
  · rw [AF.map_seq, AF.map_aid]
    exact (e i).inv_hom

end OAI.NumberTheory.Langlands.GP
