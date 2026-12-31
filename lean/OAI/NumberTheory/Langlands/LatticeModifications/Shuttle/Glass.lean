module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Belt

/-!
# Commuting squares and prefix maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


section

variable {A B C : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C]
variable {F : A ⥤ B} {G : A ⥤ C} {R : B ⥤ C} (h : F ⋙ R = G) {X Y Z : A}

include h in
lemma pointEq (X : A) : R.obj (F.obj X) = G.obj X := Functor.congr_obj h X

def send (f : F.obj X ⟶ F.obj Y) : G.obj X ⟶ G.obj Y :=
  eqToHom (pointEq h X).symm ≫ R.map f ≫ eqToHom (pointEq h Y)

lemma send_refl (f : F.obj X ⟶ F.obj Y) :
    send (R := R) rfl f = R.map f := by
  change (𝟙 _ ≫ R.map f ≫ 𝟙 _) = R.map f
  simp

lemma send_map (f : X ⟶ Y) : send h (F.map f) = G.map f := by subst G; exact send_refl _

lemma send_comp (f : F.obj X ⟶ F.obj Y) (g : F.obj Y ⟶ F.obj Z) :
    send h (f ≫ g) = send h f ≫ send h g := by simp [send]

lemma send_bij : Function.Bijective (send (X := X) (Y := Y) h) ↔
    Function.Bijective (R.map (X := F.obj X) (Y := F.obj Y)) := by
  subst G; have e : send (X := X) (Y := Y) (F := F) (R := R) rfl = R.map := funext send_refl
  rw [e]

lemma send_isIso (f : F.obj X ⟶ F.obj Y) : IsIso (send h f) ↔ IsIso (R.map f) := by
  subst G; rw [send_refl]

variable {D : Type} [Category.{0} D]

lemma send_send {H : A ⥤ D} {S : C ⥤ D} (k : G ⋙ S = H)
    {T : B ⥤ D} (t : R ⋙ S = T) (f : F.obj X ⟶ F.obj Y) :
    send k (send h f) = send (show F ⋙ T = H from by subst G H T; rfl) f := by
  subst G H T
  rw [send_refl, send_refl]
  exact (send_refl (R := R ⋙ S) f).symm

lemma send_pre (P : D ⥤ A) (x y : D) (f : F.obj (P.obj x) ⟶ F.obj (P.obj y)) :
    send h f = send (show (P ⋙ F) ⋙ R = P ⋙ G from by subst G; rfl) (X := x) (Y := y) f := rfl

end

variable {V C : Type} [Category.{0} V] [Category.{0} C] {F : V ⥤ C}

structure Glass (F : V ⥤ C) where
  L : Type
  R : Type
  [lc : Category.{0} L]
  [rc : Category.{0} R]
  left : V ⥤ L
  right : C ⥤ R
  post : L ⥤ R
  eq : left ⋙ post = F ⋙ right

attribute [instance] Glass.lc Glass.rc

namespace Glass

variable (g : Glass F)

def apply {X Y : V} (f : g.left.obj X ⟶ g.left.obj Y) :
    g.right.obj (F.obj X) ⟶ g.right.obj (F.obj Y) := send g.eq f

variable {X Y Z : V}

lemma apply_comp (f : g.left.obj X ⟶ g.left.obj Y) (e : g.left.obj Y ⟶ g.left.obj Z) :
    g.apply (f ≫ e) = g.apply f ≫ g.apply e := send_comp _ _ _

lemma apply_map (f : X ⟶ Y) : g.apply (g.left.map f) = g.right.map (F.map f) :=
  send_map _ _

structure Zoom (b a : Glass F) where
  l : b.L ⥤ a.L
  r : b.R ⥤ a.R
  hl : b.left ⋙ l = a.left
  hr : b.right ⋙ r = a.right
  commute : b.post ⋙ r = l ⋙ a.post

variable {g b a : Glass F}

lemma Zoom.move (z : Zoom b a) (f : b.left.obj X ⟶ b.left.obj Y) :
    send z.hr (b.apply f) = a.apply (send z.hl f) :=
  (send_pre z.hr F X Y _).trans ((send_send b.eq _ z.commute f).trans
    (send_send z.hl a.eq rfl f).symm)

lemma Zoom.isIso (z : Zoom b a) (f : b.left.obj X ⟶ b.left.obj Y) (h : IsIso (send z.hl f)) :
    IsIso (z.r.map (b.apply f)) := by
  rw [← send_isIso z.hr, z.move]
  exact (send_isIso a.eq _).mpr (by infer_instance)

end Glass

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
