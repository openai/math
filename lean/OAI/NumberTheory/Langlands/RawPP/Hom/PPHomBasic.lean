module

public import OAI.NumberTheory.Langlands.PPHom

/-!
# Predicate-system homomorphisms, basic operations

Identity, composition, restriction along additive functors and extensionality.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

universe u

variable {C : Ac.{u}} {S T U V : RawPP C} {X : C}

@[ext] theorem ext {f g : S.Hom T} (h : ∀ {X} (p : S.pred X), f p = g p) : f = g := by
  have : @f.app = @g.app := funext (fun _ => funext (@h _))
  cases f; cases g
  cases this
  rfl

theorem mono (f : S.Hom T) : Monotone (f.app (X := X)) :=
  fun _ _ h => inf_eq_left.mp (by rw [← f.app_inf, inf_of_le_left h])

/-- Identity. -/
protected def id (S : RawPP C) : S.Hom S where
  app p := p
  app_top := rfl
  app_bot := rfl
  app_sup _ _ := rfl
  app_inf _ _ := rfl
  app_map _ _ := rfl
  app_pre _ _ := rfl

@[simp] theorem id_app (p : S.pred X) : Hom.id S p = p := rfl

/-- Composition of system homomorphisms. -/
def comp (g : T.Hom U) (f : S.Hom T) : S.Hom U where
  app p := g (f p)
  app_top {_} := by simp only [app_top]
  app_bot {_} := by simp only [app_bot]
  app_sup _ _ := by simp only [app_sup]
  app_inf _ _ := by simp only [app_inf]
  app_map _ _ := by simp only [app_map]
  app_pre _ _ := by simp only [app_pre]

@[simp] theorem comp_app (g : T.Hom U) (f : S.Hom T) (p : S.pred X) :
    (g.comp f) p = g (f p) := rfl

@[simp] theorem comp_id (f : S.Hom T) : f.comp (.id S) = f := rfl

@[simp] theorem id_comp (f : S.Hom T) : (Hom.id T).comp f = f := rfl

theorem comp_assoc (h : U.Hom V) (g : T.Hom U) (f : S.Hom T) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

variable {B : Ac.{u}}

/-- Base change of a homomorphism. -/
def pull (f : S.Hom T) (F : AF B C) : (S.pull F).Hom (T.pull F) where
  app := f.app
  app_top := f.app_top
  app_bot := f.app_bot
  app_inf := f.app_inf
  app_sup := f.app_sup
  app_map g := f.app_map (F.map g)
  app_pre g := f.app_pre (F.map g)

theorem pull_app (f : S.Hom T) (F : AF B C) {X : B} (p : S.pred (F X)) :
    f.pull F (X := X) p = f p := rfl

@[simp] theorem pull_id (F : AF B C) : (Hom.id S).pull F = .id _ := rfl

theorem pull_comp (F : AF B C) (g : T.Hom U) (f : S.Hom T) :
    (g.comp f).pull F = (g.pull F).comp (f.pull F) := rfl

end OAI.NumberTheory.Langlands.RawPP.Hom
