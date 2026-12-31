module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# A layer of observations

Raw structure. In applications `Layer` satisfies geometric laws:
over the total matrix atlas it is an étale space with immersed diagonal
and a finite perfected qp étale chart; it is unchanged off the special fiber.
We retain the whole space (which can be nonseparated).
In particular, equivariant objects on the layer can be read on schemes
as compatible objects on étale charts, including charts equipped with
local bounded markings.

The action by changes of frame on the special fiber then determines,
by étale gluing, actions for all trait inputs. We include these actions
in the structure; the elements `lift` also facilitate direct comparisons
at points when changing between traits.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape

variable {R : Roster} {S : Shape R}

/-- Inputs allowed at a total point: tags specialize to residual.
We require vanishing on the whole parameter-zero locus scheme theoretically. -/
def Allowed {A : R.Alg} (t : R.Coord A) (q : S.inputs A) : Prop :=
  ∀ {B} (f : A ⟶ B), R.line.map f t = (0 : R.Coord B) → S.inputs.map f q = 0

lemma allowed_zero {A : R.Alg} (t : R.Coord A) :
    Allowed t (0 : S.inputs A) := fun f _ => S.map_input_zero f

lemma Allowed.map {A B : R.Alg} {t : R.Coord A} {q : S.inputs A}
    (h : Allowed t q) (f : A ⟶ B) :
    Allowed (R.line.map f t) (S.inputs.map f q) := by
  intro C g e
  rw [← S.inputs.map_comp]
  exact h _ ((R.line.map_comp ..).trans e)


set_option backward.isDefEq.respectTransparency.types false in
/-- Observation layer. -/
structure Layer (S : Shape R) where
  level : ℕ
  space : Space R.k
  t : space ⟶ R.line
  base : space ⟶ S.atlas level
  lift {A} (q : S.inputs A) (a : S.Actor level A) (x : space A)
    (h : a.Fits q) (hq : Allowed (t.app x) q) : space A
  t_lift {A} (q : S.inputs A) a x h hq :
    t.app (lift q a x h hq) = t.app x
  base_lift {A} (q : S.inputs A) a x h hq :
    base.app (lift q a x h hq) = Actor.Fits.act h (base.app x)
  map_lift {A B} (f : A ⟶ B) q a x h hq :
    space.map f (lift q a x h hq) =
      lift (S.inputs.map f q) (Actor.map f a) (space.map f x)
        (h.map f) (by rw [t.naturality]; exact hq.map f)
  lift_one {A} (q : S.inputs A) x hq :
    lift q 1 x (Actor.fits_one _) hq = x
  lift_mul {A} (q : S.inputs A) (a b : S.Actor level A) x
    (ha : a.Fits q) (hb : b.Fits q) hq :
    lift q (a * b) x (ha.mul hb) hq =
      lift q a (lift q b x hb hq) ha (by rwa [t_lift])


namespace Trait

/-- Inputs as a function of the parameter. -/
def input (T : Trait S) : R.line ⟶ S.inputs where
  app {_} t := T.eval (A := R.Coord _) t
  naturality f t := funext fun i => (T.map_eval (A := R.Coord _) t (core.map R.p f).hom i).symm

@[simp] lemma input_zero (T : Trait S) {A : R.Alg} :
    T.input.app (0 : R.Coord A) = 0 := T.eval_zero

lemma allowed (T : Trait S) {A : R.Alg} (t : R.Coord A) :
    Allowed t (T.input.app t) := by
  intro B f e
  erw [← T.input.naturality, e, T.input_zero]

end Trait

namespace Layer

open Space

attribute [simp] t_lift base_lift map_lift lift_one

variable (O : Layer S)

def forget : O.space ⟶ R.line ×ₛ S.atlas O.level :=
  prod.lift O.t O.base

lemma lift_congr {A : R.Alg} {q r : S.inputs A} {a b : S.Actor O.level A}
    {x y : O.space A} {ha hb hq hr}
    (e : q = r) (e' : a = b) (e'' : x = y) :
    O.lift q a x ha hq = O.lift r b y hb hr := by cases e; cases e'; cases e''; rfl


set_option backward.isDefEq.respectTransparency.types false in
def reframe (T : Trait S) : Reframe O.level (O.t ≫ T.input) where
  act a x h := O.lift (T.input.app (O.t.app x)) a x h (T.allowed _)
  app_act _ _ _ := by simp
  map_act f a x _ := by
    rw [O.map_lift]
    exact O.lift_congr (by simp) rfl rfl
  act_one _ := O.lift_one ..
  act_mul a b x ha hb := (O.lift_mul _ _ _ x ha hb _).trans
    (O.lift_congr (by simp) rfl rfl)

/-- Trivial observations. -/
def plain (S : Shape R) (l : ℕ) : Layer S where
  level := l
  space := R.line ×ₛ S.atlas l
  t := prod.fst ..
  base := prod.snd ..
  lift _ _ x h _ := (x.1, h.act x.2)
  t_lift _ _ _ _ _ := rfl
  base_lift _ _ _ _ _ := rfl
  map_lift _ _ _ _ _ _ := Prod.ext rfl (Actor.Fits.map_act ..)
  lift_one _ _ _ := Prod.ext rfl (Actor.Fits.act_one ..)
  lift_mul _ _ _ _ _ _ _ := Prod.ext rfl (Actor.Fits.act_mul ..)

end Layer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
