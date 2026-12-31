module

public import OAI.NumberTheory.Langlands.KitFun.Functor
public import OAI.NumberTheory.Langlands.Additive

/-!
# Repetition of group labels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.KitFun

open Lab

noncomputable section

variable {K L : LabelKit} (F : KitFun K L) (A : ALab K)

def plus : Map ((F A.lab).prod (F A.lab)) (F A.lab) :=
  (F.map (⟨_, A.plus⟩ : Map (A.lab.prod A.lab) A.lab)).comp (F.pairMap A.lab A.lab)

def minus : Map (F A.lab) (F A.lab) := F.map ⟨_, A.minus⟩

@[simp]
lemma read_plus (i : F.Coord) (x : (F A.lab).prod (F A.lab)) :
    F.read i (F.plus A x) = F.read i x.1 + F.read i x.2 := by
  simp [plus]

@[simp]
lemma read_minus (i : F.Coord) (x : F A.lab) :
    F.read i (F.minus A x) = -F.read i x := by
  simp [minus]

@[instance_reducible] def addGroup : AddCommGroup (F A.lab) :=
  letI : Zero (F A.lab) := ⟨F.diag (A := A.lab) 0⟩
  letI : Add (F A.lab) := ⟨fun x y => F.plus A (x, y)⟩
  letI : Neg (F A.lab) := ⟨F.minus A⟩
  have h0 (i) : F.read (A := A.lab) i 0 = 0 := F.read_diag ..
  have h1 (i) (x y : F A.lab) : F.read i (x + y) = F.read i x + F.read i y :=
    F.read_plus A i (x, y)
  have h2 (i) (x : F A.lab) : F.read i (-x) = -F.read i x := F.read_minus ..
  {
    add_assoc x y z := F.read_ext fun i => by simp [h1, add_assoc]
    zero_add x := F.read_ext fun i => by simp [h0, h1]
    add_zero x := F.read_ext fun i => by simp [h0, h1]
    add_comm x y := F.read_ext fun i => by simp [h1, add_comm]
    neg_add_cancel x := F.read_ext fun i => by simp [h0, h1, h2]
    nsmul := nsmulRec
    zsmul := zsmulRec
  }

/-- Transport the allowed abelian group structure to `F A.lab`. -/
@[instance_reducible] def addLab : ALab L where
  carrier := F A.lab
  str := (F A.lab).str
  addCommGroup := F.addGroup A
  plus := (F.plus A).isMap
  minus := (F.minus A).isMap

@[simp]
lemma read_zero (i : F.Coord) : F.read i (0 : F.addLab A) = 0 :=
  F.read_diag (A := A.lab) i 0

@[simp]
lemma read_add (i : F.Coord) (x y : F.addLab A) :
    F.read i (x + y : F.addLab A) = F.read i x + F.read i y :=
  F.read_plus A i (x, y)

@[simp]
lemma read_neg (i : F.Coord) (x : F.addLab A) :
    F.read i (-x : F.addLab A) = -F.read i x :=
  F.read_minus A i x

variable {A} {B : ALab K}

/-- Repeat an additive map. -/
def hom (f : A.Hom B) : (F.addLab A).Hom (F.addLab B) where
  addHom := {
    toFun := F.map f.toMap
    map_zero' := F.read_ext fun i => by simp
    map_add' x y := F.read_ext fun i => by simp
  }
  isMap' := (F.map f.toMap).isMap

@[simp]
lemma read_hom (f : A.Hom B) (i : F.Coord) (x : F.addLab A) :
    F.read i (F.hom f x) = f (F.read i x) :=
  F.read_map i f.toMap x

end

end OAI.NumberTheory.Langlands.KitFun
