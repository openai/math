/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Signature

public import OAI.NumberTheory.RankCircuits.NSA.Sections
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Prod

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

/-- An ordinary small abelian group. -/
structure StdWire where
  G : Type
  [group : AddCommGroup G]

namespace StdWire

instance : CoeSort StdWire Type := ⟨G⟩
attribute [instance] group

abbrev prod (A B : StdWire) : StdWire := ⟨A × B⟩
abbrev pi {I : Type} (A : I → StdWire) : StdWire := ⟨∀ i, A i⟩

end StdWire

/-- Internal small abelian groups. -/
abbrev Wire := Hy StdWire

namespace Wire

@[internal] def G (A : Wire) : NSA.Obj := ★(A.G)

instance : CoeSort Wire Type := ⟨fun A => A.G⟩

instance instZero (A : Wire) : Zero A := ⟨★(0)⟩
instance instAdd (A : Wire) : Add A := ⟨fun x y => ★(x+y)⟩
instance instNeg (A : Wire) : Neg A := ⟨fun x => ★(-x)⟩
instance instSub (A : Wire) : Sub A := ⟨fun x y => ★(x-y)⟩

instance (A : Wire) : AddCommGroup A where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := by standardize; exact sub_eq_add_neg
  zero_add := by standardize; exact zero_add
  add_zero := by standardize; exact add_zero
  add_assoc := by standardize; exact add_assoc
  add_comm := by standardize; exact add_comm
  neg_add_cancel := by standardize; exact neg_add_cancel

@[internal] def functionWire (A B : Wire) : Wire :=
  ★(StdWire.mk (A →+ B))

abbrev Arr (A B : Wire) : Type := functionWire A B

end Wire

scoped infixr:25 " ⇾ₕ " => Wire.Arr


variable {A B D : Wire} {I : NSA.Obj.{0}} {W Z : I → Wire}

namespace Wire

namespace Arr

@[internal] def apply (f : A ⇾ₕ B) (x : A) : B := ★(f x)
instance : CoeFun (A ⇾ₕ B) (fun _ => A → B) := ⟨apply⟩

end Arr

/-! ### Products -/

def stdEval {I : Type} (A : I → StdWire)
    (i : I) (B : StdWire) : StdWire.pi A →+ B := by
  classical
  exact if h : A i = B then h ▸ Pi.evalAddMonoidHom (fun j => (A j).G) i else 0

@[simp] theorem stdEval_self {I : Type} (A : I → StdWire)
    (i : I) : stdEval A i (A i) = Pi.evalAddMonoidHom (fun j => (A j).G) i := by
  simp [stdEval]


section std
open Classical
variable {J : Type} (Z : StdWire)

def stdSubtotal (p : J → Prop) : (J → Z) →+ Z :=
  if _ : Finite J then
    letI := Fintype.ofFinite J
    ∑ j with p j, Pi.evalAddMonoidHom _ j
  else 0

@[simp] theorem stdSubtotal_apply [Fintype J] (p : J → Prop) (x : J → Z) :
    stdSubtotal Z p x = ∑ j with p j, x j := by
  rw [stdSubtotal,dite_eq_left (by infer_instance)]
  rw [Subsingleton.elim (Fintype.ofFinite J) (inferInstance : Fintype J)]
  simp

end std

open Classical in
def stdTuple {I : Type} (A : StdWire) (W : I → StdWire)
    (f : I → GermKit.D) : A →+ StdWire.pi W :=
  AddMonoidHom.pi fun i =>
    if h : (f i).type = (A →+ W i) then cast h (f i).val else 0

@[simp] theorem stdTuple_box {I : Type} (A : StdWire) (W : I → StdWire)
    (f : ∀ i, A →+ W i) :
    stdTuple A W (fun i => ⟨_,f i⟩) = AddMonoidHom.pi f := by
  simp [stdTuple]

open Classical in
def stdSingle {I : Type} (W : I → StdWire) (i : I) (A : StdWire) : A →+ StdWire.pi W :=
  if h : W i = A then h ▸ AddMonoidHom.single (fun i => (W i).G) i else 0

open Classical in
@[simp] theorem stdSingle_self {I : Type} (W : I → StdWire) (i : I) :
    stdSingle W i (W i) = AddMonoidHom.single (fun i => (W i).G) i := by
  simp [stdSingle]


end Wire

open Wire in
abbrev ordinary : Knobs where
  Wire := Wire
  Arr := Wire.Arr
  ar := Testable
  prodCore A B := ★(A.prod B)
  idCore A := ★(AddMonoidHom.id A)
  fstCore A B := ★(AddMonoidHom.fst A B)
  sndCore A B := ★(AddMonoidHom.snd A B)
  inlCore A B := ★(AddMonoidHom.inl A B)
  inrCore A B := ★(AddMonoidHom.inr A B)
  compCore g f := ★(g.comp f)
  pairCore f g := ★(f.prod g)
  piCore A := ★[P := opack A](StdWire.pi P)
  evalCore A i := ★[P := opack A, T := A i](stdEval P i T)
  diagCore _ _ := ★({toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl})
  tupleCore {A _ W} f :=
    ★[w := opack W, F := opack fun i => ibox (f i)](stdTuple A w F)
  singleCore W i := ★[w := opack W, T := W i](stdSingle w i T)
  subtotalCore A p := ★(stdSubtotal A p)

@[internal] abbrev Wire.prod (A B : Wire) : Wire := @Knobs.prod ordinary A B
scoped infixr:35 " ×𝓌 " => Wire.prod

namespace Wire

@[internal] abbrev id (A : Wire) : A ⇾ₕ A := @Knobs.id ordinary A
@[internal] abbrev fst (A B : Wire) : A ×𝓌 B ⇾ₕ A := @Knobs.fst ordinary A B
@[internal] abbrev snd (A B : Wire) : A ×𝓌 B ⇾ₕ B := @Knobs.snd ordinary A B
@[internal] abbrev inl (A B : Wire) : A ⇾ₕ A ×𝓌 B := @Knobs.inl ordinary A B
@[internal] abbrev inr (A B : Wire) : B ⇾ₕ A ×𝓌 B := @Knobs.inr ordinary A B
@[internal] abbrev swap (A B : Wire) : A ×𝓌 B ⇾ₕ B ×𝓌 A := @Knobs.swap ordinary A B
@[internal] abbrev add (A : Wire) : A ×𝓌 A ⇾ₕ A := @Knobs.add ordinary A
@[internal] abbrev sub (A : Wire) : A ×𝓌 A ⇾ₕ A := @Knobs.sub ordinary A

namespace Arr

@[internal] abbrev comp (g : B ⇾ₕ D) (f : A ⇾ₕ B) : A ⇾ₕ D := @Knobs.Arr.comp ordinary _ _ _ g f
@[internal] abbrev pair (f : D ⇾ₕ A) (g : D ⇾ₕ B) : D ⇾ₕ A ×𝓌 B := @Knobs.Arr.pair ordinary _ _ _ f g
@[internal] abbrev prod {E : Wire} (f : A ⇾ₕ B) (g : D ⇾ₕ E) :
    A ×𝓌 D ⇾ₕ B ×𝓌 E := @Knobs.Arr.prod ordinary _ _ _ _ f g

end Arr

/-- Packed product of any family of wires over an internal index.
Semantics require internal `A` (e.g. `Legal A` and `Testable I`). The HX structure implements these
products in a bounded range of arities. -/
@[internal] abbrev pi (A : I → Wire) : Wire := @Knobs.pi ordinary _ A
@[internal] abbrev eval (A : I → Wire) (i : I) : pi A ⇾ₕ A i := @Knobs.eval ordinary _ A i
@[internal] abbrev diag (I : NSA.Obj.{0}) (A : Wire) :
    A ⇾ₕ pi (fun _ : I => A) := @Knobs.diag ordinary I A
@[internal] abbrev subtotal (A : Wire) (p : IPred I) :
    pi (fun _ : I => A) ⇾ₕ A := @Knobs.subtotal ordinary _ A p
/-- Codiagonal on finite powers. -/
@[internal] abbrev codiag (I : NSA.Obj.{0}) (A : Wire) :
    pi (fun _ : I => A) ⇾ₕ A := @Knobs.codiag ordinary I A
@[internal] abbrev tuple (f : ∀ i, A ⇾ₕ W i) : A ⇾ₕ pi W := @Knobs.tuple ordinary _ _ _ f
@[internal] abbrev block (f : ∀ i, W i ⇾ₕ Z i) : pi W ⇾ₕ pi Z := @Knobs.block ordinary _ _ _ f
@[internal] abbrev single (W : I → Wire) (i : I) : W i ⇾ₕ pi W := @Knobs.single ordinary _ W i

-- Speed up legality without unfolding the ★ terms every time.
@[legal] theorem legal_zero : Legal (fun A : Wire => (0:A)) := by legal
@[legal] theorem legal_hadd : Legal (fun (A : Wire) (x y : A) => x+y) := by legal
@[legal] theorem legal_neg : Legal (fun (A : Wire) (x : A) => -x) := by legal
@[legal] theorem legal_hsub : Legal (fun (A : Wire) (x y : A) => x-y) := by legal

@[legal] theorem legal_prod : Legal (@prod) := by legal
@[legal] theorem legal_functionWire : Legal (@functionWire) := by legal
@[legal] theorem legal_id : Legal (@id) := by legal
@[legal] theorem legal_fst : Legal (@fst) := by legal
@[legal] theorem legal_snd : Legal (@snd) := by legal
@[legal] theorem legal_inl : Legal (@inl) := by legal
@[legal] theorem legal_inr : Legal (@inr) := by legal
@[legal] theorem legal_add : Legal (@add) := by legal
@[legal] theorem legal_sub : Legal (@sub) := by legal
@[legal] theorem legal_swap : Legal (@swap) := by legal
@[legal] theorem legal_Arr_apply : Legal (@Arr.apply) := by legal
@[legal] theorem legal_Arr_comp : Legal (@Arr.comp) := by legal
@[legal] theorem legal_Arr_pair : Legal (@Arr.pair) := by legal
@[legal] theorem legal_Arr_prod : Legal (@Arr.prod) := by legal
@[simp] theorem eval_diag (A : Wire) (i : I) :
    (eval (fun _ => A) i).comp (diag _ _) = id A := by
  standardize
  simp
  rfl


@[legal] theorem legal_pi : Legal (fun (I : NSA.Obj) [Testable I] => @pi I) := by legal
@[legal] theorem legal_eval : Legal (fun (I : NSA.Obj) [Testable I] => @eval I) := by legal
@[legal] theorem legal_diag : Legal (@diag) := by legal

@[legal] theorem legal_subtotal : Legal (@subtotal) := by legal
@[legal] theorem legal_codiag : Legal (@codiag) := by legal


@[simp] theorem subtotal_empty [fin : HFinite I] :
    subtotal (I := I) A IPred.emptyP = 0 := by
  standardize with fin
  let := Fintype.ofFinite I
  dsimp [StdWire.pi]
  ext; simp

theorem subtotal_plus [fin : HFinite I] (A : Wire) {p : IPred I} {i : I} (hi : i ∉ p) :
    subtotal A (IPred.plus i p) = eval (fun _ => A) i + subtotal A p := by
  standardize with fin hi
  classical
  let := Fintype.ofFinite I
  dsimp [StdWire.pi]
  ext j x
  by_cases hj : j = i
  · subst j; simp [hi]
  · simp [hj, Ne.symm hj]


@[legal] theorem legal_tuple : Legal (fun A (I : NSA.Obj) [Testable I] => @tuple A I) := by legal
@[legal] theorem legal_block : Legal (fun (I : NSA.Obj) [Testable I] => @block I) := by legal

theorem eval_tuple [Testable I] {f : ∀ i, A ⇾ₕ W i} {i : I}
    (hW : Legal W := by legal) (hf : Legal f := by legal) :
    (eval W i).comp (tuple f) = f i := by
  obtain ⟨W,rfl⟩ := hW.internal
  obtain ⟨f,h,rfl⟩ := hf.sections
  standardize
  simp; rfl


theorem eval_block [Testable I] {f : ∀ i, W i ⇾ₕ Z i} {i : I}
    (hW : Legal W := by legal) (hZ : Legal Z := by legal) (hf : Legal f := by legal) :
    (eval Z i).comp (block f) = (f i).comp (eval W i) := by
  exact eval_tuple hZ (show Legal (fun i => (f i).comp (eval W i)) from by legal)

@[legal] theorem legal_single : Legal (fun (I : NSA.Obj) [Testable I] => @single I) := by legal

theorem eval_single_self [Testable I] {i : I} (hW : Legal W := by legal) :
    (eval W i).comp (single W i) = Wire.id _ := by
  obtain ⟨W,rfl⟩ := hW.internal
  standardize
  ext; simp

theorem eval_single_of_ne [Testable I] {i j : I} (h : j ≠ i) (hW : Legal W := by legal) :
    (eval W j).comp (single W i) = 0 := by
  obtain ⟨W,rfl⟩ := hW.internal
  standardize with h
  ext; simp [h]


theorem codiag_single [fin : HFinite I] (A : Wire) (i : I) :
    (codiag I A).comp (single (fun _ => A) i) = Wire.id _ := by
  standardize with fin
  classical
  let := Fintype.ofFinite I
  dsimp [StdWire.pi]
  ext; simp

theorem comp_codiag [fin : HFinite I] (f : A ⇾ₕ B) :
    f.comp (codiag I A) = (codiag I B).comp (block (fun _ => f)) := by
  standardize with fin
  classical
  let := Fintype.ofFinite I
  dsimp [StdWire.pi]
  apply AddMonoidHom.ext; intro x
  simp

end Wire


instance {I : NSA.Obj.{0}} [Testable I] : ordinary.Ar I := ⟨inferInstance⟩

private theorem toTest {I : NSA.Obj.{0}} [a : ordinary.Ar I] : Testable I := a.size

attribute [local instance] toTest in
instance : ordinary.Coherent where
  legal_zero := by legal
  legal_hadd := by legal
  legal_neg := by legal
  legal_hsub := by legal
  legal_prod := by legal
  legal_id := by legal
  legal_comp := by legal
  legal_pair := by legal
  legal_fst := by legal
  legal_snd := by legal
  legal_inl := by legal
  legal_inr := by legal
  legal_pi := by legal
  legal_tuple := by legal
  legal_eval := by legal
  legal_diag := by legal
  legal_single := by legal
  legal_subtotal := by legal
  fst_inl := by intros; standardize; rfl
  fst_inr := by intros; standardize; rfl
  snd_inl := by intros; standardize; rfl
  snd_inr := by intros; standardize; rfl
  sum_id := by
    intros
    standardize
    dsimp [StdWire.prod]
    ext <;> simp
  fst_pair := by intros; standardize; rfl
  snd_pair := by intros; standardize; rfl

  eval_diag A i := Wire.eval_diag A i
  subtotal_empty {_} _ {_} := @Wire.subtotal_empty _ _ (@Testable.finite _ toTest)
  subtotal_plus {_} _ := @Wire.subtotal_plus _ (@Testable.finite _ toTest)
  eval_tuple {_} _ {_ _} := @Wire.eval_tuple _ _ _ toTest
  eval_single_self {_} _ {_} := @Wire.eval_single_self _ _ toTest
  eval_single_of_ne {_} _ {_} := @Wire.eval_single_of_ne _ _ toTest
  codiag_single {_} _ := @Wire.codiag_single _ (@Testable.finite _ toTest)
  comp_codiag {_} _ {_ _} := @Wire.comp_codiag _ _ _ (@Testable.finite _ toTest)

abbrev ordinarySig (G : Scale) : Sig G where
  toKnobs := ordinary
  arity := inferInstance

end OAI.NumberTheory.RankCircuits.HX
