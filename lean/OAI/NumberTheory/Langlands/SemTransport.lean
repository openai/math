module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Transporting a semitensor along a fully faithful functor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac}

/-- A pair of objects corresponding along F. -/
structure AF.Token (F : AF C D) where
  left : C
  right : D
  via : IsoA right (F left)

variable {F : AF C D}

def AF.token (F : AF C D) (X : C) : F.Token := ⟨X,F X,IsoA.refl _⟩

namespace AF.Token
variable (x y : F.Token)

/-- Matching arrows. -/
def Rel (f : Mor x.left y.left) (g : Mor x.right y.right) : Prop :=
  x.via.hom ≫ₐ F.map f = g ≫ₐ y.via.hom

def read (hf : F.Full) (g : Mor x.right y.right) : Mor x.left y.left :=
  hf.preimage (x.via.inv ≫ₐ g ≫ₐ y.via.hom)

def readIso (hf : F.Full) (hh : F.Faithful) (e : IsoA x.right y.right) :
    IsoA x.left y.left :=
  hf.preimageIso hh (x.via.symm.trans (e.trans y.via))

theorem rel_read (hf : F.Full) (g : Mor x.right y.right) :
    Rel x y (read x y hf g) g := by
  simp [Rel, read]

theorem rel_readIso (hf : F.Full) (hh : F.Faithful) (e : IsoA x.right y.right) :
    Rel x y (readIso x y hf hh e).hom e.hom :=
  rel_read ..

theorem refl : Rel x x (aid _) (aid _) := by simp [Rel]

variable {x y} {z : F.Token} {f f' : Mor x.left y.left} {g g' : Mor x.right y.right}

theorem Rel.seq {u : Mor y.left z.left} {v : Mor y.right z.right}
    (h : Rel x y f g) (k : Rel y z u v) :
    Rel x z (f ≫ₐ u) (g ≫ₐ v) := by
  unfold Rel at *
  rw [F.map_seq,← Mor.seq_assoc,h,Mor.seq_assoc,k,Mor.seq_assoc]

theorem Rel.add (h : Rel x y f g) (k : Rel x y f' g') : Rel x y (f+f') (g+g') := by
  unfold Rel at *
  rw [F.map_add,Mor.seq_add,h,k,Mor.add_seq]

theorem Rel.eq (h : Rel x y f g) (k : Rel x y f' g') (hh : F.Faithful) (e : g = g') : f = f' := by
  subst g'
  exact hh (x.via.hom_isIso.cancel_left.mp (h.trans k.symm))
end AF.Token

theorem AF.related (F : AF C D) {X Y} (f : Mor X Y) :
    (F.token X).Rel (F.token Y) f (F.map f) := by simp [Token.Rel,token]

/-- Data for semitensor transport. -/
structure SemTransport (F : AF C D) [SemTensor D] where
  obj : C → C → C
  mul (X Y : C) : IsoA (F X ⊗ₒ F Y) (F (obj X Y))
  full : F.Full
  faithful : F.Faithful

namespace SemTransport
variable [SemTensor D] (s : SemTransport F)
open AF.Token
variable {A B D₀ X Y Z : C}



def times (x y : F.Token) : F.Token where
  left := s.obj x.left y.left
  right := x.right ⊗ₒ y.right
  via := (x.via.tensor y.via).trans (s.mul _ _)

def map (f : Mor X A) (g : Mor Y B) : Mor (s.obj X Y) (s.obj A B) :=
  s.full.preimage ((s.mul X Y).inv ≫ₐ F.map f ⊗ₐ F.map g ≫ₐ (s.mul A B).hom)

theorem mul_nat (f : Mor X A) (g : Mor Y B) :
    (s.mul X Y).hom ≫ₐ F.map (s.map f g) = F.map f ⊗ₐ F.map g ≫ₐ (s.mul A B).hom := by
  simp [map]

theorem rel_map {x y x' y' : F.Token}
    {f : Mor x.left x'.left} {g : Mor y.left y'.left}
    {f' : Mor x.right x'.right} {g' : Mor y.right y'.right}
    (h : Rel x x' f f') (k : Rel y y' g g') :
    Rel (s.times x y) (s.times x' y') (s.map f g) (f' ⊗ₐ g') := by
  unfold Rel at h k
  change (_ ⊗ₐ _ ≫ₐ (s.mul _ _).hom) ≫ₐ F.map (s.map f g) =
    _ ≫ₐ _ ⊗ₐ _ ≫ₐ _
  rw [Mor.seq_assoc,s.mul_nat,← Mor.seq_assoc,← tMap_seq,h,k,tMap_seq,Mor.seq_assoc]

def braid (X Y : C) : IsoA (s.obj X Y) (s.obj Y X) :=
  s.full.preimageIso s.faithful
    ((s.mul X Y).symm.trans ((tBraid _ _).trans (s.mul Y X)))

theorem braid_comm (X Y : C) :
    (s.mul X Y).hom ≫ₐ F.map (s.braid X Y).hom = (tBraid _ _).hom ≫ₐ (s.mul Y X).hom := by
  simp [braid, AF.Full.map_preimageIso_hom]

theorem rel_braid (x y : F.Token) :
    Rel (s.times x y) (s.times y x) (s.braid _ _).hom (tBraid _ _).hom := by
  change (_ ⊗ₐ _ ≫ₐ (s.mul _ _).hom) ≫ₐ F.map (s.braid _ _).hom = _ ≫ₐ _ ⊗ₐ _ ≫ₐ _
  rw [Mor.seq_assoc,s.braid_comm,← Mor.seq_assoc,tBraid_nat,Mor.seq_assoc]

def src (X Y Z : C) :=
  ((s.mul X Y).tensor (IsoA.refl (F Z))).trans (s.mul (s.obj X Y) Z)

def tgt (X Y Z : C) :=
  ((IsoA.refl (F X)).tensor (s.mul Y Z)).trans (s.mul X (s.obj Y Z))

def assoc (X Y Z : C) : IsoA (s.obj (s.obj X Y) Z) (s.obj X (s.obj Y Z)) :=
  s.full.preimageIso s.faithful
    ((s.src X Y Z).symm.trans ((tAssoc _ _ _).trans (s.tgt X Y Z)))

theorem assoc_comm (X Y Z : C) :
    (s.src X Y Z).hom ≫ₐ F.map (s.assoc X Y Z).hom =
      (tAssoc _ _ _).hom ≫ₐ (s.tgt X Y Z).hom := by
  simp [assoc, AF.Full.map_preimageIso_hom]

theorem via_src (x y z : F.Token) :
    (s.times (s.times x y) z).via.hom =
      (x.via.hom ⊗ₐ y.via.hom) ⊗ₐ z.via.hom ≫ₐ (s.src _ _ _).hom := by
  simp [times,IsoA.tensor,src,← Mor.seq_assoc, ← tMap_seq]

theorem via_tgt (x y z : F.Token) :
    (s.times x (s.times y z)).via.hom =
      x.via.hom ⊗ₐ y.via.hom ⊗ₐ z.via.hom ≫ₐ (s.tgt _ _ _).hom := by
  simp [times,IsoA.tensor,tgt,← Mor.seq_assoc, ← tMap_seq]

theorem rel_assoc (x y z : F.Token) :
    Rel (s.times (s.times x y) z) (s.times x (s.times y z)) (s.assoc _ _ _).hom (tAssoc _ _ _).hom := by
  unfold Rel
  erw [via_src,via_tgt,Mor.seq_assoc,assoc_comm, ← Mor.seq_assoc,tAssoc_nat,Mor.seq_assoc]
  rfl

@[instance_reducible] def tensor : SemTensor C where
  tObj := s.obj
  tMap := s.map
  tMap_aid X Y :=
    (s.rel_map (refl (F.token X)) (refl (F.token Y))).eq (refl _) s.faithful (tMap_aid ..)
  tMap_seq f f' g g' :=
    (s.rel_map ((F.related f).seq (F.related f')) ((F.related g).seq (F.related g'))).eq
      ((s.rel_map (F.related f) (F.related g)).seq (s.rel_map (F.related f') (F.related g')))
      s.faithful (tMap_seq ..)
  add_tMap f f' g :=
    (s.rel_map ((F.related f).add (F.related f')) (F.related g)).eq
      ((s.rel_map (F.related f) (F.related g)).add (s.rel_map (F.related f') (F.related g)))
      s.faithful (add_tMap ..)
  tMap_add f g g' :=
    (s.rel_map (F.related f) ((F.related g).add (F.related g'))).eq
      ((s.rel_map (F.related f) (F.related g)).add (s.rel_map (F.related f) (F.related g')))
      s.faithful (tMap_add ..)
  tAssoc := s.assoc
  tBraid := s.braid
  tAssoc_nat f g h :=
    ((s.rel_map (s.rel_map (F.related f) (F.related g)) (F.related h)).seq (s.rel_assoc ..)).eq
      ((s.rel_assoc ..).seq (s.rel_map (F.related f) (s.rel_map (F.related g) (F.related h))))
      s.faithful (tAssoc_nat ..)
  tBraid_nat f g :=
    ((s.rel_map (F.related f) (F.related g)).seq (s.rel_braid ..)).eq
      ((s.rel_braid ..).seq (s.rel_map (F.related g) (F.related f)))
      s.faithful (tBraid_nat ..)
  tSymmetry X Y :=
    ((s.rel_braid (F.token X) (F.token Y)).seq (s.rel_braid ..)).eq
      (refl _) s.faithful (tSymmetry ..)
  tPentagon W X Y Z :=
    ((s.rel_map (s.rel_assoc (F.token W) (F.token X) (F.token Y)) (refl (F.token Z))).seq
      ((s.rel_assoc ..).seq (s.rel_map (refl _) (s.rel_assoc ..)))).eq
      ((s.rel_assoc ..).seq (s.rel_assoc ..)) s.faithful (tPentagon ..)
  tHexagon X Y Z :=
    ((s.rel_assoc (F.token X) (F.token Y) (F.token Z)).seq
      ((s.rel_braid ..).seq (s.rel_assoc ..))).eq
      ((s.rel_map (s.rel_braid ..) (refl _)).seq
        ((s.rel_assoc ..).seq (s.rel_map (refl _) (s.rel_braid ..))))
      s.faithful (tHexagon ..)

@[instance_reducible] def supply : @STFun C D s.tensor _ := letI := s.tensor; {

  toAF := F
  mul := s.mul
  mul_nat f g := (s.mul_nat f g).symm
  braid := s.braid_comm
  assoc X Y Z := by
    rw [← Mor.seq_assoc]
    exact s.assoc_comm ..
}

def ofEquiv (h : F.IsEquiv) : SemTransport F where
  full := h.full
  faithful := h.faithful
  obj X Y := h.essSurj.preimage (F X ⊗ₒ F Y)
  mul _ _ := (h.essSurj.iso _).symm

end SemTransport
end OAI.NumberTheory.Langlands
