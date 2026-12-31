module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
public import Mathlib.Data.Fintype.Prod

/-! # Doubling a scene for contact sampling

Side `false` is called central. Slot labels and their contacts are
external. Rational changes of frame act diagonally on a doubled scene;
this action (instance local to the scope) is for sampling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

def Roster.duo (R : Roster) : Roster where
  toGround := R.toGround
  I := Bool × R.I

variable {R : Roster}

def Shape.duo (S : Shape R) : Shape R.duo where
  profile a := S.profile a.2
  neutral a := S.neutral a.2

variable {S : Shape R} {F : FieldOver R.toGround}

namespace Scene

def duo (C : Scene S F) : Scene S.duo F where
  tag a := C.tag ⟨a.1.2,a.2⟩

variable {C : Scene S F}

def mate (x : C.duo.Strings) (b : Bool) : C.Strings :=
  fun i => x (b,i)

def twice (x y : C.Strings) : C.duo.Strings
  | (false,i) => x i
  | (true,i) => y i

@[simp] lemma mate_false (x y : C.Strings) : mate (twice x y) false = x := rfl

@[simp] lemma mate_true (x y : C.Strings) : mate (twice x y) true = y := rfl

@[simp] lemma twice_mate (x : C.duo.Strings) :
    twice (mate x false) (mate x true) = x :=
  funext (by rintro ⟨(_|_),_⟩ <;> rfl)

lemma duo_ball {x y : C.duo.Strings} {s} :
    y ∈ C.duo.ball x s ↔ ∀ b, mate y b ∈ C.ball (mate x b) s :=
  ⟨fun h b i => h (b,i),fun h i => h i.1 i.2⟩

end Scene

def Roster.duoDiagonal (R : Roster) : R.JAll →* R.duo.JAll where
  toFun g i := g i.2
  map_one' := rfl
  map_mul' _ _ := rfl

namespace Duo
variable {C : Scene S F}

set_option backward.isDefEq.respectTransparency.types false in
scoped instance : MulAction R.JAll C.duo.Strings := MulAction.compHom _ R.duoDiagonal

open Scene

lemma mate_smul (g : R.JAll) (x : C.duo.Strings) (b) :
    mate (g • x) b = g • mate x b := rfl

lemma smul_twice (g : R.JAll) (x y : C.Strings) :
    g • twice x y = twice (g • x) (g • y) :=
  (twice_mate _).symm

end Duo

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
