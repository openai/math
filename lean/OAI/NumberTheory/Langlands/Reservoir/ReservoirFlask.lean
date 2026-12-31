module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirBottle
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirTip

/-! Comparison of effective tips with raw year-objects in the metal. -/
public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open Depths DG _root_.CategoryTheory
open scoped Ac

variable {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)
  [Serre.Available.{0}] [∀ i, QLinear (P i).C] [Brew] [Db.Law] [U.CI] [BUP.Law]
  {d : ℝ} (k : d ≤ w)

abbrev flask (X : (U.brew P).N) : (D U P w).Obj :=
  (Db.stepUp U (ap P w)).obj (bottle U P w k X)

abbrev flaskMap (X Y) (f : U.Shaft P X Y) : flask U P w k X ⟶ flask U P w k Y :=
  (Db.stepUp U (ap P w)).map (bottleMap U P w k X Y f).cat

def flaskIso (X) : (cmp U P w).obj (tip U P w k X) ≅ flask U P w k X :=
  (cmpUp U P w).app _ ≪≫ (Db.stepUp ..).mapIso (bottled U P w k X).cat

theorem flask_raw {e : ℝ} (l : e ≤ w) (X Y) (f : U.PaneArrows P k l X Y) :
    (cmp U P w).h.map ((Db.up (basin U P w)).map (U.paneRaw P k l X Y f).cat) ≫
        (flaskIso U P w l Y).hom =
      (flaskIso U P w k X).hom ≫
        (Db.stepUp U (ap P w)).map
          ((pool U P w).map (bottle U P w k X) (bottle U P w l Y) f).cat := by
  simp only [flaskIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  erw [← Functor.comp_map, (cmpUp U P w).hom.naturality_assoc]
  erw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun a ↦ _ ≫ (Db.stepUp U (ap P w)).map a) (bottled_raw U P w k l X Y f)

theorem flask_natural (X Y) (f : U.Shaft P X Y) :
    (cmp U P w).h.map (tipMap U P w k X Y f) ≫ (flaskIso U P w k Y).hom =
      (flaskIso U P w k X).hom ≫ flaskMap U P w k X Y f := by
  unfold tipMap
  erw [← U.paneRaw_bmat P k]
  exact flask_raw ..

theorem flask_shorten (X) :
    (cmp U P w).h.map (shorten U P w k X) ≫ (flaskIso U P w k X).hom =
      (flaskIso U P w le_rfl X).hom ≫
        (Db.stepUp U (ap P w)).map (drink U P w k X).cat := by
  unfold shorten
  erw [← U.paneRaw_down P le_rfl]
  exact flask_raw ..

end OAI.NumberTheory.Langlands.Reservoir
