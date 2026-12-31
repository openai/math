module

public import OAI.NumberTheory.Langlands.LabelCat.Backend.LabelCatDot

/-!
# Singleton normal forms

An array with an isomorphism to a singleton. We transport the Hom
description and its laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LabelCat.Backend

universe u v w
open scoped Ac SG


/-- A matrix object with specified isomorphism to a singleton. -/
structure Packet (C : Ac.{u}) (G : SG.{v,w}) where
  obj : Mat.cat C G
  dot : Dot C G
  e : IsoA obj dot.obj

namespace Packet

variable {C : Ac} {G : SG}

def dec (x y : Packet C G) : Mor x.obj y.obj ≃+ Entry x.dot.key y.dot.key :=
  let cast : Mor x.obj y.obj ≃+ Mor x.dot.obj y.dot.obj := {
    toFun := fun f => x.e.inv ≫ₐ f ≫ₐ y.e.hom
    invFun := fun f => x.e.hom ≫ₐ f ≫ₐ y.e.inv
    left_inv := by intro; simp
    right_inv := by intro; simp
    map_add' := by intros; simp [Mor.add_seq, Mor.seq_add] }
  cast.trans (Dot.dec x.dot y.dot)

def s (x y : Packet C G) (g : GA x.dot.lab y.dot.lab) (f : Mor x.dot.base y.dot.base) :
    Mor x.obj y.obj :=
  x.e.hom ≫ₐ x.dot.s y.dot g f ≫ₐ y.e.inv

-- Definitionally generator via dec.
theorem s_eq (x y : Packet C G) (g f) :
    s x y g f = (dec x y).symm (Entry.single x.dot.key y.dot.key g f) := rfl

theorem s_id (x : Packet C G) : aid x.obj = s x x (.id _) (aid _) := by
  simp [s]


theorem s_seq (x y z : Packet C G) (g f g' f') :
    s x y g f ≫ₐ s y z g' f' = s x z (g ≫₉ g') (f ≫ₐ f') := by
  unfold s
  rw [← Dot.s_seq]; simp

section Sum
open bip

@[instance_reducible]
def sum (x y : Packet C G) (g : GA x.dot.lab y.dot.lab) : Packet C G where
  obj := bip x.obj y.obj
  dot := x.dot.sum y.dot
  e := (bip.iso x.e y.e).trans (Dot.pack x.dot y.dot g)

variable (x y : Packet C G) (g : GA x.dot.lab y.dot.lab)

theorem s_fst :
    fst (X := x.obj) (Y := y.obj) =
      s (sum x y g) x (.id x.dot.lab) (fst (X := x.dot.base) (Y := y.dot.base)) := by
  change _ = (bip.map x.e.hom y.e.hom ≫ₐ (Dot.pack x.dot y.dot g).hom) ≫ₐ
    Dot.first x.dot y.dot ≫ₐ x.e.inv
  rw [← Dot.pack_first _ _ g]
  simp

theorem s_snd :
    snd (X := x.obj) (Y := y.obj) =
      s (sum x y g) y g (snd (X := x.dot.base) (Y := y.dot.base)) := by
  change _ = (bip.map x.e.hom y.e.hom ≫ₐ (Dot.pack x.dot y.dot g).hom) ≫ₐ
    Dot.second x.dot y.dot g ≫ₐ y.e.inv
  rw [← Dot.pack_second]
  simp

theorem s_inl :
    inl (X := x.obj) (Y := y.obj) =
      s x (sum x y g) (.id x.dot.lab) (inl (X := x.dot.base) (Y := y.dot.base)) := by
  change _ = x.e.hom ≫ₐ Dot.left x.dot y.dot ≫ₐ (Dot.pack x.dot y.dot g).inv ≫ₐ
    bip.map x.e.inv y.e.inv
  rw [← Dot.pack_left _ _ g]
  simp

theorem s_inr :
    inr (X := x.obj) (Y := y.obj) =
      s y (sum x y g) g.inv (inr (X := x.dot.base) (Y := y.dot.base)) := by
  change _ = y.e.hom ≫ₐ Dot.right x.dot y.dot g ≫ₐ (Dot.pack x.dot y.dot g).inv ≫ₐ
    bip.map x.e.inv y.e.inv
  rw [← Dot.pack_right]
  simp

end Sum

section Tensor

variable [Tensor C]

@[instance_reducible]
def mul (x y : Packet C G) : Packet C G where
  obj := x.obj ⊗ₒ y.obj
  dot := x.dot * y.dot
  e := x.e.tensor y.e

@[instance_reducible]
def unit : Packet C G where
  obj := tUnit _
  dot := 1
  e := .refl _

theorem s_mul (x x' y y' : Packet C G) (g f g' f') :
    s x x' g f ⊗ₐ s y y' g' f' = s (mul x y) (mul x' y') (g ⊗₉ g') (f ⊗ₐ f') := by
  unfold s
  rw [tMap_seq, tMap_seq, Dot.s_pair]
  rfl

omit [Tensor C] in
theorem square (x y : Packet C G) {g f} {a : Mor x.obj y.obj} {b : Mor x.dot.obj y.dot.obj}
    (h : x.dot.s y.dot g f = b)
    (q : x.e.hom ≫ₐ b = a ≫ₐ y.e.hom) :
    a = s x y g f := by
  rw [s, h, ← Mor.seq_assoc, q]
  simp

theorem s_assoc (x y z : Packet C G) :
    (tAssoc x.obj y.obj z.obj).hom =
      s (mul (mul x y) z) (mul x (mul y z))
        (.assoc x.dot.lab y.dot.lab z.dot.lab)
        (tAssoc x.dot.base y.dot.base z.dot.base).hom :=
  square (mul (mul x y) z) (mul x (mul y z)) (Dot.s_assoc x.dot y.dot z.dot)
    (tAssoc_nat x.e.hom y.e.hom z.e.hom)

theorem s_braid (x y : Packet C G) :
    (tBraid x.obj y.obj).hom =
      s (mul x y) (mul y x) (.braid x.dot.lab y.dot.lab)
        (tBraid x.dot.base y.dot.base).hom :=
  square (mul x y) (mul y x) (Dot.s_braid x.dot y.dot) (tBraid_nat x.e.hom y.e.hom)

theorem s_lUnit (x : Packet C G) :
    (tLUnit x.obj).hom = s (mul unit x) x (.lUnit x.dot.lab) (tLUnit x.dot.base).hom :=
  square (mul unit x) x (Dot.s_lUnit x.dot) (tLUnit_nat x.e.hom)

theorem s_rUnit (x : Packet C G) :
    (tRUnit x.obj).hom = s (mul x unit) x (.rUnit x.dot.lab) (tRUnit x.dot.base).hom :=
  square (mul x unit) x (Dot.s_rUnit x.dot) (tRUnit_nat x.e.hom)

end Tensor
end Packet
end OAI.NumberTheory.Langlands.LabelCat.Backend
