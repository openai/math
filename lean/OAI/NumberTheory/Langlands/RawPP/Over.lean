module

public import OAI.NumberTheory.Langlands.PPHom

/-!
# Homomorphisms over additive functors

`S.Over F T` is a homomorphism `S.Hom (T.pull F)` to a pullback, repackaged with values
literally in `T.pred` for easier rewriting and elaboration. It also supports different
universes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP

variable {C D E : Ac}

/-- Homomorphisms of PP systems over an additive functor. -/
structure Over (S : RawPP C) (F : AF C D) (T : RawPP D) where
  app : ∀ {X}, S.pred X → T.pred (F X)
  app_top {X} : app (⊤ : S.pred X) = ⊤
  app_bot {X} : app (⊥ : S.pred X) = ⊥
  app_sup {X} (p q : S.pred X) : app (p ⊔ q) = app p ⊔ app q
  app_inf {X} (p q : S.pred X) : app (p ⊓ q) = app p ⊓ app q
  app_map {X Y} (f : Mor X Y) (p) : app (S.map f p) = T.map (F.map f) (app p)
  app_pre {X Y} (f : Mor X Y) (q) : app (S.pre f q) = T.pre (F.map f) (app q)

variable {S : RawPP C} {T : RawPP D} {U : RawPP E}
variable {F : AF C D} {G : AF D E} {X : C}

namespace Over

instance : CoeFun (S.Over F T) (fun _ => {X : C} → S.pred X → T.pred (F X)) :=
  ⟨fun h => @h.app⟩

attribute [simp] app_top app_bot app_sup app_inf app_map app_pre

@[ext] theorem ext {f g : S.Over F T} (h : ∀ {X} (p : S.pred X), f p = g p) : f = g := by
  have : @f.app = @g.app := funext fun _ => funext fun p => h p
  cases f; cases g; cases this; rfl

theorem mono (h : S.Over F T) : Monotone (h.app (X := X)) :=
  fun _ _ hp => inf_eq_left.mp (by rw [← app_inf, inf_eq_left.mpr hp])

/-- Identity. -/
protected def id (S : RawPP C) : S.Over (AF.id _) S :=
  ⟨fun p => p, rfl, rfl, by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

@[simp] theorem id_app (p : S.pred X) : Over.id S p = p := rfl

/-- Composition. -/
def seq (f : S.Over F T) (g : T.Over G U) : S.Over (F.seq G) U where
  app p := g (f p)
  app_top {_} := by rw [app_top, app_top]
  app_bot {_} := by rw [app_bot, app_bot]
  app_sup _ _ := by rw [app_sup, app_sup]
  app_inf _ _ := by rw [app_inf, app_inf]
  app_map _ _ := by rw [app_map, app_map]; rfl
  app_pre _ _ := by rw [app_pre, app_pre]; rfl

@[simp] theorem seq_app (f : S.Over F T) (g : T.Over G U) (p : S.pred X) :
    f.seq g p = g (f p) := rfl

end Over

/-- Homomorphism over identity. -/
def Hom.overId {T : RawPP C} (h : S.Hom T) : S.Over (AF.id _) T :=
  ⟨h.app, h.app_top, h.app_bot, h.app_sup, h.app_inf, h.app_map, h.app_pre⟩

@[simp] theorem Hom.overId_app {T : RawPP C} (h : S.Hom T) (p : S.pred X) :
    h.overId p = h p := rfl

section SameUniverse

universe u

variable {C D : Ac.{u}} {S : RawPP C} {T : RawPP D} {F : AF C D}

/-- As a homomorphism to a pullback. -/
def Over.toHom (h : S.Over F T) : S.Hom (T.pull F) :=
  ⟨h.app, h.app_top, h.app_bot, h.app_sup, h.app_inf, h.app_map, h.app_pre⟩

/-- From a homomorphism to a pullback. -/
def Hom.asOver (h : S.Hom (T.pull F)) : S.Over F T :=
  ⟨h.app, h.app_top, h.app_bot, h.app_sup, h.app_inf, h.app_map, h.app_pre⟩

@[simp] theorem Over.toHom_asOver (h : S.Over F T) : h.toHom.asOver = h := rfl

@[simp] theorem Hom.asOver_toHom (h : S.Hom (T.pull F)) : h.asOver.toHom = h := rfl

/-- Inclusion of a pullback. -/
def pullOver (T : RawPP D) (F : AF C D) : (T.pull F).Over F T :=
  ⟨fun p => p, rfl, rfl, by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

theorem pullOver_app {X} (p : (T.pull F).pred X) : T.pullOver F p = p := rfl

end SameUniverse

end OAI.NumberTheory.Langlands.RawPP
