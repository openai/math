module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirDerived
public import OAI.NumberTheory.Langlands.UFrame.BasinOre
public import OAI.NumberTheory.Langlands.DG.Db.IntegerPin

/-! Tips in the effective coefficients; identification on tips. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir

open CategoryTheory.Langlands
open Depths DG _root_.CategoryTheory
open scoped Ac

variable {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)
  [Serre.Available.{0}] [∀ i, QLinear (P i).C] [Brew]
  {d : ℝ} (k : d ≤ w)

/-- A pane, in effective coefficients. -/
abbrev tip (X : (U.brew P).N) : (Eff U P w).Obj :=
  (Db.up (basin U P w)).obj ((U.brew P).W.pane k X)

abbrev tipMap (X Y) (f : U.Shaft P X Y) :
    tip U P w k X ⟶ tip U P w k Y :=
  (Db.up (basin U P w)).map ((U.brew P).W.paneCoeff k (U.bmat P X Y f)).cat

abbrev full := tip U P w le_rfl
abbrev fullMap := tipMap U P w le_rfl

abbrev shorten (X) : full U P w X ⟶ tip U P w k X :=
  (Db.up (basin U P w)).map ((U.brew P).W.paneDown le_rfl k X).cat


theorem shorten_nat (X Y) (f : U.Shaft P X Y) :
    fullMap U P w X Y f ≫ shorten U P w k Y =
      shorten U P w k X ≫ tipMap U P w k X Y f := by
  unfold fullMap shorten tipMap
  erw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ ((U.brew P).W.paneCoeff_down _ k (U.bmat P X Y f))

variable [Db.Law]

def wideFull {v : Width} (h : v ≤ w) (X) :
    (effWide U P h).obj (full U P v X) ≅ tip U P w h X :=
  (Db.driveUp (basinWide U P h) _).app _

theorem wideFull_nat {v : Width} (h : v ≤ w) (X Y) (f : U.Shaft P X Y) :
    (effWide U P h).h.map (fullMap U P v X Y f) ≫ (wideFull U P w h Y).hom =
      (wideFull U P w h X).hom ≫ tipMap U P w h X Y f :=
  (Db.driveUp (basinWide U P h) _).hom.naturality (U.shaft P v X Y f)


variable {U P w} {E : DGCat.{0}} [Stable E]
  {F G : Eff U P w ⟶ E} {Q : Cuts E.triCat} {q : ℝ}

theorem tip_pin (hf : Db.Sent Q q F.h) (hg : Db.Sent Q q G.h)
    (u : ∀ X, F.obj (full U P w X) ≅ G.obj (full U P w X))
    (n : ∀ X Y f, F.h.map (fullMap U P w X Y f) ≫ (u Y).hom =
      (u X).hom ≫ G.h.map (fullMap U P w X Y f)) :
    F = G ∧ ∃ v : F.h ≅ G.h, ∀ X, v.hom.app (full U P w X) = (u X).hom := by
  let R : _ → basin U P w := ((U.brew P).W.panel w).obj
  have s : EpiGenerates R := (U.brew P).W.panel_covers w
  refine Db.pin (A := basin U P w) s hf hg u ?_
  intro X Y f
  obtain ⟨a, b, _, i, h⟩ := U.shaft_frac P w X Y f
  have i' : IsIso (show (_ : basin U P w) ⟶ _ from U.shaft P w X X a) := ⟨i⟩
  have : IsIso (fullMap U P w X X a) := (Db.up (basin U P w)).map_isIso _
  have e : fullMap U P w X X a ≫ (Db.up (basin U P w)).map f.cat = fullMap U P w X Y b :=
    ((Db.up _).map_comp (U.shaft P w X X a) f).symm.trans (congrArg _ h)
  erw [← cancel_epi (F.h.map (fullMap U P w X X a)), ← Category.assoc, ← Functor.map_comp,
    e, n, ← e, Functor.map_comp, ← Category.assoc, ← n, Category.assoc]

end OAI.NumberTheory.Langlands.Reservoir
