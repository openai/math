module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Smith
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnMap

/-!
# A roof agreeing with raw atlas data gives a glaze
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space
variable {R : Roster} {S S' : Shape R}

lemma glazes
    {O : Layer S} {T : Trait S} {M : Model O T} {T' : Trait S'}
    {U : Space R.k} {src : U ⟶ M.space}
    (r : Reed S') (P : Arch M (.plain S' r.level) T' src)
    {f} (u : GD.Map (M.foyer src) r.act.gd f)
    (h : Together (u.trans r.e.map)
      (P.topMap.trans (Layer.equivariant_spBase _).map)) :
    ∃ g : P.Glaze r.layer, Together u (g.map.trans r.openDry_equivariant.map) := by
  have b : r.act.Equivariant r.layer.spAct (inv r.openDry) :=
    r.openDry_equivariant.cancel (fun {_} => r.dry_injective)
      (by rw [IsIso.inv_hom_id]; exact r.act.equivariant_id)
  let v := u.trans b.map
  have k : Together u (v.trans r.openDry_equivariant.map) := by
    have g := (b.together_trans r.openDry_equivariant).trans
      ((b.trans r.openDry_equivariant).together r.act.equivariant_id (IsIso.inv_hom_id _))
    rw [Reframe.Equivariant.gd_refl] at g
    exact (g.pre u).symm
  have d := (r.openDry_equivariant.together_trans r.e).trans
    ((r.openDry_equivariant.trans r.e).together r.layer.equivariant_spBase (by
      ext A x : 2
      exact r.dry_over x))
  have a := (d.pre v).symm.trans ((k.symm.post r.e.map).trans h)
  refine ⟨⟨_,v,a.obj,?_⟩,k⟩
  intro A z
  trans ((v.trans r.layer.equivariant_spBase.map).arr.app z).actor
  · exact (Shape.Actor.lower_refl _).symm
  erw [a.arr]
  exact Shape.Actor.lower_refl _

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
