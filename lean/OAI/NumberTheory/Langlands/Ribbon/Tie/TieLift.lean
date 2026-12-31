module
public import OAI.NumberTheory.Langlands.Ribbon.Tie
public import OAI.NumberTheory.Langlands.Tensor.OnStamp
public import OAI.CategoryTheory.Langlands.TensorInterchange

/-! Using ties to normalize arrows in an enlarged category with the same
objects and tensor. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Ribbon.Tie

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] {D : Tensor.OnStamp (Tensor.stamp C)}

abbrev arrow (D : Tensor.OnStamp (Tensor.stamp C)) (X Y : C) :=
  Mor (C := D.cat) X Y

structure Drift (D : Tensor.OnStamp (Tensor.stamp C)) where
  map {X Y : C} : Mor X Y → arrow D X Y
  id (X) : map (aid X) = aid _
  seq {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) :
    map (f ≫ₐ g) = map f ≫ₐ map g
  tensor {X Y Z P : C} (f : Mor X Y) (g : Mor Z P) :
    map (f ⊗ₐ g) = map f ⊗ₐ map g
  interchange (X Y Z P : C) :
    map (tInterchange X Y Z P).hom = (tInterchange (C := D.cat) X Y Z P).hom

variable {J : Ribbon C} {X Y Z X' Y' A B T A' B' : C} {x y z x' y' : ℝ}
  (a : Tie J X x A) (b : Tie J Y y B) (d : Tie J Z z T)
  (a' : Tie J X' x' A') (b' : Tie J Y' y' B')
  (j : Drift D)

def over (f : arrow D X Y) : arrow D A B :=
  j.map a.iso.hom ≫ₐ f ⊗ₐ j.map (J.change x y) ≫ₐ j.map b.iso.inv

theorem over_map (f : Mor X Y) :
    a.over b j (j.map f) = j.map (a.nor b f) := by
  rw [over, nor, holdMap, j.seq, j.seq, j.tensor]

theorem over_aid :
    a.over a j (aid _) = aid _ := by
  rw [← j.id, over_map, nor_aid, j.id]

set_option backward.isDefEq.respectTransparency.types false in
theorem over_add (f g : arrow D X Y) :
    a.over b j (f+g) = a.over b j f + a.over b j g := by
  unfold over
  erw [add_tMap, Mor.add_seq, Mor.seq_add]

theorem over_seq (h : x = y) (f : arrow D X Y) (g : arrow D Y Z) :
    a.over d j (f ≫ₐ g) = a.over b j f ≫ₐ b.over d j g := by
  unfold over
  erw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc (j.map b.iso.inv), ← j.seq,
    b.iso.inv_hom, j.id, Mor.aid_seq, ← Mor.seq_assoc (f ⊗ₐ _), ← tMap_seq,
    ← j.seq, Ribbon.change_seq_left J h]

set_option backward.isDefEq.respectTransparency.types false in
private theorem across (J : Ribbon C)
    (f : arrow D X X') (g : arrow D Y Y') (x y : ℝ) :
    j.map (J.holdMul X x Y y _ rfl).hom ≫ₐ (f ⊗ₐ g) ⊗ₐ j.map (J.change (x+y) (x+y)) =
      (f ⊗ₐ j.map (J.change x x)) ⊗ₐ (g ⊗ₐ j.map (J.change y y)) ≫ₐ
        j.map (J.holdMul X' x Y' y _ rfl).hom := by
  simp [Ribbon.holdMul, j.seq, j.interchange, IsoA.tensor, j.tensor, j.id]

  erw [← Mor.seq_assoc (_ ⊗ₐ _) (tInterchange ..).hom,
    tInterchange_nat, Mor.seq_assoc (tInterchange ..).hom, tMap_aid, ← tMap_seq, ← tMap_seq]
  simp
  erw [Mor.seq_aid (f ⊗ₐ g)]

theorem over_eq (f : arrow D X Y) (g : arrow D A B)
    (h : j.map a.iso.hom ≫ₐ f ⊗ₐ j.map (J.change x y) = g ≫ₐ j.map b.iso.hom) :
    a.over b j f = g := by
  erw [over, ← Mor.seq_assoc, h, Mor.seq_assoc, ← j.seq, b.iso.hom_inv, j.id, Mor.seq_aid]

theorem over_slide (f : arrow D X Y) :
    a.over b j f ≫ₐ j.map b.iso.hom =
      j.map a.iso.hom ≫ₐ f ⊗ₐ j.map (J.change x y) := by
  erw [over, Mor.seq_assoc, Mor.seq_assoc, ← j.seq, b.iso.inv_hom, j.id, Mor.seq_aid]

set_option backward.isDefEq.respectTransparency.types false in
theorem over_pair (h : x = x') (k : y = y')
    (f : arrow D X X') (g : arrow D Y Y') :
    (a.pair b).over (a'.pair b') j (f ⊗ₐ g) = a.over a' j f ⊗ₐ b.over b' j g := by
  subst x' y'
  apply over_eq
  rw [pair_hom, pair_hom, j.seq, j.seq, j.tensor, j.tensor, Mor.seq_assoc,
    across j J, ← Mor.seq_assoc, ← tMap_seq,
    ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _), ← tMap_seq, over_slide, over_slide]

set_option backward.isDefEq.respectTransparency.types false in
def Drift.strict
    (map : ∀ {X Y : C}, Mor X Y → arrow D X Y)
    (id : ∀ X, map (aid X) = aid _)
    (seq : ∀ {X Y Z} (f : Mor X Y) (g : Mor Y Z), map (f ≫ₐ g) = map f ≫ₐ map g)
    (tensor : ∀ {X Y Z P} (f : Mor X Y) (g : Mor Z P), map (f ⊗ₐ g) = map f ⊗ₐ map g)
    (assoc : ∀ X Y Z, map (tAssoc X Y Z).hom = (tAssoc (C := D.cat) X Y Z).hom)
    (assoc' : ∀ X Y Z, map (tAssoc X Y Z).inv = (tAssoc (C := D.cat) X Y Z).inv)
    (braid : ∀ X Y, map (tBraid X Y).hom = (tBraid (C := D.cat) X Y).hom) : Drift D :=
  ⟨map, id, seq, tensor, fun _ _ _ _ ↦ by
    simp [tInterchange, seq, IsoA.tensor, tensor, id, assoc, assoc', braid]
    rfl⟩

end OAI.NumberTheory.Langlands.Ribbon.Tie
