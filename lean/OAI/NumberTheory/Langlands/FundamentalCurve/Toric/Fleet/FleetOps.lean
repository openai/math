module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Fleet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree

/-!
# Fleet operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}

namespace Fleet
variable (X Y : Fleet rel A)

instance : Zero (Fleet rel A) :=
  ⟨⟨fun _ => 0, fun _ => BS.free_zero, fun _ => BS.simple_zero, fun _ _ _ => rfl⟩⟩

instance : Max (Fleet rel A) := ⟨fun X Y =>
  { atI i := X i ⊔ Y i
    free i := (X.free i).sup (Y.free i)
    simple i := (X.simple i).sup (Y.simple i)
    respects i j h := congrArg₂ (· ⊔ ·) (X.respects i j h) (Y.respects i j h) }⟩

def scale (r : ℝ) : Fleet rel A where
  atI i := (X i).scale r
  free i := (X.free i).scale _
  simple i := (X.simple i).scale _
  respects i j h := congrArg (·.scale r) (X.respects i j h)

def addConst (r : ℝ) : Fleet rel A where
  atI i := (X i).addConst r
  free i := (X.free i).addConst _
  simple i := (X.simple i).addConst _
  respects i j h := congrArg (·.addConst r) (X.respects i j h)

def mv (e : Link A B) : Fleet rel B where
  atI i := (X i).mv e
  free i := (X.free i).mv _
  simple i := (X.simple i).mv _
  respects i j h := congrArg (·.mv e) (X.respects i j h)

def const (F : BS A) (f : F.Free) (s : F.Simple) : Fleet rel A :=
  ⟨fun _ => F, fun _ => f, fun _ => s, fun _ _ _ => rfl⟩

@[simp] lemma zero_apply (i : ι) : (0 : Fleet rel A) i = 0 := rfl
@[simp] lemma sup_apply (i : ι) : (X ⊔ Y) i = X i ⊔ Y i := rfl
@[simp] lemma scale_apply (r : ℝ) (i : ι) : X.scale r i = (X i).scale r := rfl
@[simp] lemma addConst_apply (r : ℝ) (i : ι) :
    X.addConst r i = (X i).addConst r := rfl
@[simp] lemma mv_apply (e : Link A B) (i : ι) :
    X.mv e i = (X i).mv e := rfl
@[simp] lemma const_apply (F : BS A) (f : F.Free) (s : F.Simple) (i : ι) :
    const (rel := rel) F f s i = F := rfl

variable [NeutralTensor R]

def tensor (Z : Fleet rel B) : Fleet rel (A ⊗ᵣ B) where
  atI i := X i ⊗ₛ Z i
  free i := (X.free i).tensor (Z.free i)
  simple i := (X.simple i).tensor (Z.simple i)
  respects i j h := congrArg₂ (· ⊗ₛ ·) (X.respects i j h) (Z.respects i j h)

@[simp] lemma tensor_apply (Z : Fleet rel B) (i : ι) :
    X.tensor Z i = X i ⊗ₛ Z i := rfl

end Fleet
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
