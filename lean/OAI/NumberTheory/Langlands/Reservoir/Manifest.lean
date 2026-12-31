module
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
public import OAI.NumberTheory.Langlands.Reservoir.Freight
public import OAI.NumberTheory.Langlands.Reservoir.Aqueduct
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirFlask

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open DG _root_.CategoryTheory
variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]
  {E : DGCat.{0}} [Stable E]

variable [U.CI] [BUP.Law]
  {Ω : Feed U P w E} {Q : Price E.triCat} {p : ℝ} {r : ℂ}

/-- Live payload identification on loaded generators and edges. -/
structure Manifest (Ω : Feed U P w E) (m : ∀ i, (P i).S.Move) (z : (U.brew P).N)
    (Γ : E.Obj ⥤ (D U P w).Obj) where
  pin (X) : Γ.obj (Ω.top X) ≅ flask U P w le_rfl (z ⊗ₒ X)
  square (X Y f) :
    Γ.map (Ω.valve X Y f) ≫ (pin Y).hom =
      (pin X).hom ≫ flaskMap U P w le_rfl _ _ (laden U P m z X Y f)

namespace Manifest
variable {m : ∀ i, (P i).S.Move} {z : (U.brew P).N} {Γ : E.Obj ⥤ (D U P w).Obj}
  (t : Manifest Ω m z Γ) (s : Fed Ω Q p r)

/-- Positive Γ payload for L, compared at full pane width. -/
@[expose] def freight :
    Freight m z (s.L.h ⋙ Γ) (cmp U P w).h where
  iso X := Γ.mapIso (s.streamIso X).symm ≪≫ t.pin X ≪≫ (flaskIso U P w le_rfl _).symm
  fac X Y f :=
    (((CommSq.mk (s.stream_nat X Y f)).vert_inv.map Γ).vert_comp <|
      (CommSq.mk (t.square X Y f)).vert_comp <|
      (CommSq.mk (flask_natural U P w le_rfl _ _ (laden U P m z X Y f))).vert_inv).w

end Manifest

lemma positive_cmp :
    Positive (dPrice U P w).toCuts (-1/2) (cmp U P w).h where
  exact := (cmp U P w).exact
  sent M :=
    ⟨(cmp_shows U P w).high (Db.lands _ M).1, (cmp_shows U P w).low (Db.lands _ M).2⟩

end OAI.NumberTheory.Langlands.Reservoir
