module

public import OAI.NumberTheory.Langlands.EntropyLabels

/-!
# Repetition functors on labels

A `KitFun` is a finite-product preserving functor on the category of labels
and allowed maps. For simplicity, we restrict to functors realized by sets
of admissible tuples (possibly on infinite indexing sets). In particular we
can check identities coordinatewise.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Lab

/-- A repetition functor. -/
structure KitFun (K L : LabelKit) where
  obj : Lab K → Lab L
  map : ∀ {A B}, Map A B → Map (obj A) (obj B)
  pairMap : ∀ A B, Map ((obj A).prod (obj B)) (obj (A.prod B))
  Coord : Type
  read : ∀ {A}, Coord → obj A → A
  read_map : ∀ {A B} (i : Coord) (f : Map A B) x, read i (map f x) = f (read i x)
  read_pairMap : ∀ {A B} (i : Coord) x, read i (pairMap A B x) = (read i x.1, read i x.2)
  read_ext : ∀ {A} {x y : obj A}, (∀ i, read i x = read i y) → x = y

namespace KitFun

noncomputable section

variable {K L M : LabelKit}

instance : CoeFun (KitFun K L) (fun _ => Lab K → Lab L) := ⟨obj⟩
attribute [coe] KitFun.obj
attribute [simp] read_map read_pairMap

variable (F : KitFun K L)
variable {A B C D : Lab K}

@[simp]
lemma map_id (A : Lab K) : F.map (.id A) = .id _ :=
  Map.ext fun _ => F.read_ext fun i => by simp

lemma map_comp (g : Map B C) (f : Map A B) :
    F.map (g.comp f) = (F.map g).comp (F.map f) :=
  Map.ext fun _ => F.read_ext fun i => by simp

/-- Action on bijections. -/
def gate (e : Gate A B) : Gate (F A) (F B) where
  toEquiv := {
    toFun := F.map e.toMap
    invFun := F.map e.symm.toMap
    left_inv x := F.read_ext fun i => by simp
    right_inv y := F.read_ext fun i => by simp
  }
  isMap' := (F.map e.toMap).isMap

@[simp]
lemma read_gate (i : F.Coord) (e : Gate A B) (x : F A) :
    F.read i (F.gate e x) = e (F.read i x) :=
  F.read_map i e.toMap x

@[simp]
lemma gate_refl (A : Lab K) : F.gate (.refl A) = .refl _ :=
  Gate.ext fun _ => F.read_ext fun i => by simp

@[simp]
lemma symm_gate (e : Gate A B) : (F.gate e).symm = F.gate e.symm := rfl

lemma gate_trans (e : Gate A B) (d : Gate B C) :
    F.gate (e.trans d) = (F.gate e).trans (F.gate d) :=
  Gate.ext fun _ => F.read_ext fun i => by simp

/-- Constant tuple. -/
def diag (x : A) : F A := F.map (.const K.unit A x) (Classical.ofNonempty)

@[simp] lemma read_diag (i : F.Coord) (x : A) : F.read i (F.diag x) = x :=
  F.read_map i _ _

theorem subsingleton (A : Lab K) [Subsingleton A] : Subsingleton (F A) :=
  ⟨fun _ _ => F.read_ext fun _ => Subsingleton.elim ..⟩

/-- Tensor unit comparison. -/
def unit : Gate L.unit (F K.unit) where
  toEquiv := {
    toFun _ := F.diag (A := K.unit) ()
    invFun _ := ()
    left_inv _ := rfl
    right_inv _ := F.read_ext fun _ => rfl
  }
  isMap' := .const ..

/-- Product comparison. -/
def mul (A B : Lab K) : Gate ((F A).prod (F B)) (F (A.prod B)) where
  toEquiv := {
    toFun := F.pairMap A B
    invFun x := (F.map (.fst A B) x, F.map (.snd A B) x)
    left_inv x := by
      apply Prod.ext
      · exact F.read_ext fun i => by simp
      · exact F.read_ext fun i => by simp
    right_inv x := F.read_ext fun i => by simp; rfl
  }
  isMap' := (F.pairMap A B).isMap

@[simp]
lemma read_mul (i : F.Coord) (x : (F A).prod (F B)) :
    F.read i (F.mul A B x) = (F.read i x.1, F.read i x.2) :=
  F.read_pairMap i x

@[simp]
lemma read_mul_fst (i : F.Coord) (x : F (A.prod B)) :
    F.read i ((F.mul A B).symm x).1 = (F.read i x).1 :=
  F.read_map i (.fst _ _) x

@[simp]
lemma read_mul_snd (i : F.Coord) (x : F (A.prod B)) :
    F.read i ((F.mul A B).symm x).2 = (F.read i x).2 :=
  F.read_map i (.snd _ _) x

lemma mul_nat (e : Gate A C) (d : Gate B D) :
    ((F.gate e).prod (F.gate d)).trans (F.mul C D) =
      (F.mul A B).trans (F.gate (e.prod d)) :=
  Gate.ext fun _ => F.read_ext fun i => by simp

lemma assoc (A B C : Lab K) :
    ((F.mul A B).prod (.refl (F C))).trans
      ((F.mul _ C).trans (F.gate (.assoc A B C))) =
    (Gate.assoc (F A) (F B) (F C)).trans
      (((Gate.refl _).prod (F.mul B C)).trans (F.mul _ _)) :=
  Gate.ext fun _ => F.read_ext fun i => by simp

lemma swap (A B : Lab K) :
    (F.mul A B).trans (F.gate (.swap A B)) =
      (Gate.swap (F A) (F B)).trans (F.mul B A) :=
  Gate.ext fun _ => F.read_ext fun i => by simp

lemma prodUnit (A : Lab K) :
    ((Gate.refl (F A)).prod F.unit).trans ((F.mul _ _).trans (F.gate (.prodUnit A))) =
      Gate.prodUnit (F A) :=
  Gate.ext fun _ => F.read_ext fun i => by simp

lemma unitProd (A : Lab K) :
    (F.unit.prod (.refl (F A))).trans ((F.mul _ _).trans (F.gate (.unitProd A))) =
      Gate.unitProd (F A) :=
  Gate.ext fun _ => F.read_ext fun i => by simp

/-- Identity functor. -/
def id (K : LabelKit) : KitFun K K where
  obj A := A
  map f := f
  pairMap _ _ := .id _
  Coord := Unit
  read _ x := x
  read_map _ _ _ := rfl
  read_pairMap _ _ := rfl
  read_ext h := h ()

variable (G : KitFun L M)

/-- Apply `F` then `G`. -/
def seq : KitFun K M where
  obj A := G (F A)
  map f := G.map (F.map f)
  pairMap A B := (G.map (F.pairMap A B)).comp (G.pairMap _ _)
  Coord := F.Coord × G.Coord
  read i x := F.read i.1 (G.read i.2 x)
  read_map i f x := by simp
  read_pairMap i x := by simp
  read_ext h := G.read_ext fun j => F.read_ext fun i => h (i, j)

lemma seq_gate (e : Gate A B) : (F.seq G).gate e = G.gate (F.gate e) := rfl

lemma seq_mul (A B : Lab K) :
    (F.seq G).mul A B = (G.mul _ _).trans (G.gate (F.mul A B)) :=
  Gate.ext fun _ => rfl

lemma seq_unit :
    (F.seq G).unit = G.unit.trans (G.gate F.unit) :=
  Gate.ext fun _ => (F.seq G).read_ext fun _ => rfl

end

end KitFun

end OAI.NumberTheory.Langlands
