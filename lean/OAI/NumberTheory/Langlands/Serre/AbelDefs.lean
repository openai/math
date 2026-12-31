module

public import OAI.NumberTheory.Langlands.AbelConcrete

/-!
# Serre quotients

`Serre C` is a Serre class in an abelian category C. Its null objects are closed under sub- and
quotient objects and extensions. The Serre quotient is the abelian localization inverting all
arrows with null kernel and cokernel.

We give the interface; existence will be provided separately.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u v

structure Serre (C : Ac) [Abel C] where
  null : C → Prop
  zero : null 0
  exact : ∀ ⦃X Y Z : C⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA f g →
    (null Y ↔ null X ∧ null Z)

namespace Serre

variable {C : Ac}

/-- Auxiliary data building a category on the same objects and an identity-on-objects functor
to it. -/
structure Data (C : Ac.{u}) where
  Hom : C → C → Type u
  [group (X Y : C) : AddCommGroup (Hom X Y)]
  seq : {X Y Z : C} → Hom X Y → Hom Y Z → Hom X Z
  map : {X Y : C} → Mor X Y → Hom X Y
  map_seq : ∀ {X Y Z} (f : Mor X Y) (g : Mor Y Z), map (f ≫ₐ g) = seq (map f) (map g)
  map_add : ∀ {X Y} (f g : Mor X Y), map (f + g) = map f + map g
  id_seq : ∀ {X Y} (f : Hom X Y), seq (map (aid _)) f = f
  seq_id : ∀ {X Y} (f : Hom X Y), seq f (map (aid _)) = f
  seq_assoc : ∀ {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    seq (seq f g) h = seq f (seq g h)
  add_seq : ∀ {X Y Z} (f f' : Hom X Y) (g : Hom Y Z), seq (f + f') g = seq f g + seq f' g
  seq_add : ∀ {X Y Z} (f : Hom X Y) (g g' : Hom Y Z), seq f (g + g') = seq f g + seq f g'

attribute [instance] Data.group

namespace Data

variable (d : Data C)

lemma map_zero (X Y : C) : d.map (0 : Mor X Y) = 0 :=
  add_left_cancel ((d.map_add (0 : Mor X Y) 0).symm.trans (by simp))

@[instance_reducible] def cat : Ac where
  Carrier := C
  Hom := d.Hom
  id X := d.map (aid X)
  seq := d.seq
  id_seq := d.id_seq
  seq_id := d.seq_id
  seq_assoc := d.seq_assoc
  add_seq := d.add_seq
  seq_add := d.seq_add
  zero := 0
  id_zero := by rw [Mor.aid_zero, d.map_zero]
  plus := bip
  fst := d.map bip.fst
  snd := d.map bip.snd
  inl := d.map bip.inl
  inr := d.map bip.inr
  inl_fst _ _ := by rw [← d.map_seq, bip.inl_fst]
  inl_snd _ _ := by rw [← d.map_seq, bip.inl_snd, d.map_zero]
  inr_fst _ _ := by rw [← d.map_seq, bip.inr_fst, d.map_zero]
  inr_snd _ _ := by rw [← d.map_seq, bip.inr_snd]
  total _ _ := by rw [← d.map_seq, ← d.map_seq, ← d.map_add, bip.total]

@[instance_reducible] def F : AF C d.cat where
  obj X := X
  map := d.map
  map_seq := d.map_seq
  map_add := d.map_add
  map_aid _ := rfl

end Data

variable [Abel C]

/-- A Serre quotient. It is enough to specify an exact functor with the right kernel and a right
roofs property. -/
structure Quo (S : Serre C) where
  data : Data C
  [abelCat' : Abel data.cat]
  exact' : data.F.Exact
  null_iff' : ∀ X : C, S.null X ↔ aid (data.F X) = 0
  roof' : ∀ {X Y : C} (g : Mor (data.F X) (data.F Y)),
    ∃ (W : C) (s : Mor W X) (f : Mor W Y),
      ((data.F.map s).Monic ∧ (data.F.map s).Epic) ∧ data.F.map s ≫ₐ g = data.F.map f

variable {S : Serre C}

namespace Quo

variable (Q : S.Quo)

@[instance_reducible] def cat : Ac := Q.data.cat

instance : Abel Q.cat := Q.abelCat'

/-- The quotient functor. Strictly preserves the choices of binary biproducts and zero object. -/
@[instance_reducible] def F : AF C Q.cat := Q.data.F

/-- Inverse of `Q.F.obj`. Inverses by definitional equality. -/
@[instance_reducible] def repr (X : Q.cat) : C := X

theorem exact : Q.F.Exact := Q.exact'

theorem null_iff (X : C) : S.null X ↔ aid (Q.F X) = 0 := Q.null_iff' _

end Quo

/-- Availability of Serre quotients. -/
class Available : Prop where
  exists_quo (C : Ac.{u}) [Abel C] (S : Serre C) : Nonempty S.Quo

/-- A choice of Serre quotient. -/
noncomputable def quo {C : Ac.{u}} [Abel C] [Available.{u}] (S : Serre C) : S.Quo :=
  Classical.choice (Available.exists_quo C S)

end Serre

end OAI.NumberTheory.Langlands
