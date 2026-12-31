module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Read
public import OAI.NumberTheory.Langlands.Cube.Total
import OAI.NumberTheory.Langlands.Cube.Triangle
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


namespace Test.Reading
open Cube cpx

variable {ι : Type} {S : Test ι} {D : Type*}
    [Category.{0} D] [Preadditive D] [Linear ℚ D]
variable (R : S.Reading D) {n : ℕ}

@[instance_reducible]
def diagram (X : Vtx n ⥤ S.Packet) (h : ∀ v, R.dom (X.obj v)) :
    Vtx n ⥤ D :=
  FullDom.lift X h ⋙ R.eval

lemma apply_tot (X : Vtx n ⥤ S.Packet) (h) :
    R.apply (tot X) h = tot (R.diagram X h) := by
  erw [diagram, ← map_tot]
  have : tot X = (map (FullDom.inc R.dom)).obj (tot (FullDom.lift X h)) :=
    (map_tot (FullDom.lift X h) (FullDom.inc _)).symm
  have aux (Y Z) (e : Y = (map (FullDom.inc R.dom)).obj Z) (k) :
      R.apply Y k = (map R.eval).obj Z := by
    subst Y
    rw [apply,scope_map_inc]
  exact aux _ _ this _

lemma acyclic_tot_iso {X Y : Vtx n ⥤ D} (e : X ≅ Y) (h : Acyclic (tot X)) :
    Acyclic (tot Y) :=
  fun k => (h k).of_iso ((totFunctor n D).mapIso e)

end Test.Reading
end OAI.NumberTheory.Langlands.LatticeModifications
