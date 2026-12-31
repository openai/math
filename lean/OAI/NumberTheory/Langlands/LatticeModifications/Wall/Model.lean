module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stage.Stage

/-!
# Wall stages and models

A special stage over a layer is an equivariant space over its special fiber.
A model is an equivariant space over its total space. As with stages and layers
we keep geometric properties as separate predicates; thus `Model` itself does
not say, for example, that the space is a vertical modification.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape

variable {R : Roster} {S : Shape R}

def Shape.zeroInput (S : Shape R) (X : Space R.k) : X ⟶ S.inputs where
  app _ := 0
  naturality _ _ := (S.map_input_zero _).symm

namespace Layer

variable (O : Layer S)

/-- Special fiber, at the origin of the perfect parameter line. -/
def sp : Space R.k where
  obj A := {x : O.space A // O.t.app x = (0 : R.Coord A)}
  map f x := ⟨O.space.map f x.1, by
    rw [O.t.naturality, x.2]; exact map_zero (core.map R.p f).hom⟩
  map_id _ := Subtype.ext (O.space.map_id _)
  map_comp _ _ _ := Subtype.ext (O.space.map_comp ..)

def spIncl : O.sp ⟶ O.space where
  app := Subtype.val
  naturality _ _ := rfl

def spBase : O.sp ⟶ S.atlas O.level := O.spIncl ≫ O.base


def spAct : Reframe O.level (S.zeroInput O.sp) where
  act a x h := ⟨O.lift 0 a x.1 h (allowed_zero _), (O.t_lift ..).trans x.2⟩
  app_act _ _ _ := rfl
  map_act _ _ _ _ := Subtype.ext
    ((O.map_lift ..).trans (O.lift_congr (S.map_input_zero _) rfl rfl))
  act_one _ := Subtype.ext (O.lift_one ..)
  act_mul _ _ _ ha hb := Subtype.ext (O.lift_mul _ _ _ _ ha hb _)

lemma equivariant_spIncl (T : Trait S) :
    O.spAct.Equivariant (O.reframe T) O.spIncl :=
  Reframe.equivariant_mk
    (fun x => (congrArg _ x.2).trans (T.input_zero))
    (fun _ x _ => O.lift_congr
      ((congrArg _ x.2).trans (T.input_zero)).symm rfl rfl)

end Layer

abbrev Special (O : Layer S) := Stage O.spAct

abbrev Model (O : Layer S) (T : Trait S) := Stage (O.reframe T)

namespace Model

variable {O : Layer S} {T : Trait S}

def special (M : Model O T) : Special O :=
  M.pull (O.equivariant_spIncl T)

def spIncl (M : Model O T) : M.special.space ⟶ M.space :=
  M.pullMap _

lemma equivariant_spIncl (M : Model O T) :
    M.special.act.Equivariant M.act M.spIncl :=
  M.pull_equivariant _

end Model

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
