module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx

/-! # Products of CDGAs; raw elements

The product of stalks is a CDGA. Homogeneous elements which are also
global sections are exactly the terms of the global sections complex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

namespace CDGA

variable {I : Type u}

/-- The pointwise product. -/
@[implicit_reducible]
def family (A : I → CDGA.{v}) : CDGA where
  carrier := (i : I) → A i
  deg j :=
    { carrier := {x | ∀ i, x i ∈ (A i).deg j}
      zero_mem' _ := zero_mem _
      add_mem' h k i := add_mem (h i) (k i)
      neg_mem' h i := neg_mem (h i) }
  sign :=
    { toFun x i := (A i).sign (x i)
      map_zero' := funext fun i => map_zero (A i).sign
      map_one' := funext fun i => map_one (A i).sign
      map_add' _ _ := funext fun i => map_add (A i).sign ..
      map_mul' _ _ := funext fun i => map_mul (A i).sign .. }
  sign_sign _ := funext fun i => (A i).sign_sign _
  one_mem i := (A i).one_mem
  mul_mem h k i := (A i).mul_mem (h i) (k i)
  sign_even he h := funext fun i => (A i).sign_even he (h i)
  sign_odd ho h := funext fun i => (A i).sign_odd ho (h i)
  comm_even he h _ := funext fun i => (A i).comm_even he (h i) _
  comm_odd ho h _ := funext fun i => (A i).comm_odd ho (h i) _
  mul_self_odd ho h := funext fun i => (A i).mul_self_odd ho (h i)
  d :=
    { toFun x i := (A i).d (x i)
      map_zero' := funext fun i => map_zero (A i).d
      map_add' _ _ := funext fun i => map_add (A i).d .. }
  d_mem h i := (A i).d_mem (h i)
  d_mul _ _ := funext fun i => (A i).d_mul ..
  d_sign _ := funext fun i => (A i).d_sign ..
  d_d _ := funext fun i => (A i).d_d ..

def familyEval (A : I → CDGA.{v}) (i : I) : (family A).Hom (A i) where
  f := Pi.evalRingHom (fun j => (A j).carrier) i
  map_mem h := h i
  map_sign _ := rfl
  map_d _ := rfl

def toFamily {A : I → CDGA.{v}} {B : CDGA} (f : (i : I) → B.Hom (A i)) :
    B.Hom (family A) where
  f := RingHom.pi (fun i => (f i).f)
  map_mem h i := (f i).map_mem h
  map_sign _ := funext fun i => (f i).map_sign _
  map_d _ := funext fun i => (f i).map_d _

section
variable (A : I → CDGA.{v})

@[simp] lemma family_zero_apply (i : I) :
    (0 : family A) i = 0 := rfl

@[simp] lemma family_one_apply (i : I) :
    (1 : family A) i = 1 := rfl

@[simp] lemma family_neg_apply (x : family A) (i : I) :
    (-x : family A) i = -x i := rfl

@[simp] lemma family_add_apply (x y : family A) (i : I) :
    (x + y : family A) i = x i + y i := rfl

@[simp] lemma family_sub_apply (x y : family A) (i : I) :
    (x - y : family A) i = x i - y i := rfl

@[simp] lemma family_mul_apply (x y : family A) (i : I) :
    (x * y : family A) i = x i * y i := rfl

lemma family_d_apply (x : family A) (i : I) : (family A).d x i = (A i).d (x i) := rfl

lemma family_sign_apply (x : family A) (i : I) :
    (family A).sign x i = (A i).sign (x i) := rfl

end

end CDGA

namespace CDGASh

variable {S T : Site} (A : CDGASh S)

/-- The CDGA structure on `A.Raw`. -/
abbrev raw : CDGA := CDGA.family A.stalk

/-- Value in the raw forms of a section in degree i. -/
def rawVal (i : ℤ) : A.cx.globalCx.E i →+ A.raw where
  toFun x p := (x.app p ()).val
  map_zero' := rfl
  map_add' _ _ := rfl

variable {i j : ℤ}

lemma rawVal_injective (i : ℤ) : Function.Injective (A.rawVal i) := by
  intro x y h
  apply Sheets.Hom.ext
  funext p z
  exact GA.Piece.ext (congrFun h p)

lemma rawVal_deg (x : A.cx.globalCx.E i) : A.rawVal i x ∈ A.raw.deg i :=
  fun p => (x.app p ()).property

lemma rawVal_global (x : A.cx.globalCx.E i) : A.sheets.Global (A.rawVal i x) :=
  x.isGlobal

lemma exists_rawVal (a : A.raw) (d : a ∈ A.raw.deg i) (h : A.sheets.Global a) :
    ∃ x, A.rawVal i x = a :=
  ⟨(A.cx.sheets i).mkGlobal (fun p => ⟨a p, d p⟩) h, rfl⟩

lemma rawVal_d (h : i + 1 = j) (x : A.cx.globalCx.E i) :
    A.rawVal j (A.cx.globalCx.d h x) = A.raw.d (A.rawVal i x) := by subst j; rfl

variable {A} {B : CDGASh T}

def Arrow.raw (u : A.Arrow B) : A.raw.Hom B.raw where
  f := u.toMap.rawMap
  map_mem h p := (u.toMap.app p).map_mem (h _)
  map_sign _ := funext fun p => (u.toMap.app p).map_sign _
  map_d _ := funext fun p => (u.toMap.app p).map_d _

lemma Arrow.raw_global (u : A.Arrow B) {a : A.raw} (h : A.sheets.Global a) :
    B.sheets.Global (u.raw.f a) :=
  u.toMap.map.global (u.base.pull_global h)

variable {R : Type*} [CommRing R]

def ConstMap.raw (u : A.ConstMap R) : R →+* A.raw where
  toFun x p := (u.app p x).val.val
  map_zero' := by funext p; simp
  map_one' := by funext p; simp
  map_mul' _ _ := by funext p; simp
  map_add' _ _ := by funext p; simp

lemma rawVal_smul (u : A.ConstMap R) (r : R) (x : A.cx.globalCx.E i) :
    letI := u.scalar
    A.rawVal i (r • x) = u.raw r * A.rawVal i x := rfl

end CDGASh
end OAI.NumberTheory.Transcendence
