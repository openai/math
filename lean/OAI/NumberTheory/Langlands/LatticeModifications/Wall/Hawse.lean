module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RattleRoofBeacon
public import OAI.NumberTheory.Langlands.AG.GD.Cart

/-! # Stairs of special fibres over raw -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Shape

variable {R : Roster} {S : Shape R}

open Reframe in
lemma Special.tether_cart {O : Layer S} (X : Special O) : X.baseMap.Cart := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A a b h h'
    have ha : Actor.lower le_rfl a.actor = Actor.lower le_rfl b.actor :=
      congrArg Arrow.actor h
    exact Arrow.ext h' ((Actor.lower_refl _).symm.trans (ha.trans (Actor.lower_refl _)))
  · intro A a x h
    refine ⟨⟨x, a.actor, ?_⟩, Arrow.ext h.symm (Actor.lower_refl _), rfl⟩
    rw [← X.equivariant_base.inputs]
    rw [← h]
    exact a.fits

namespace Model

open Langlands

variable {T : Trait S} (M : Model (Layer.plain S 1) T) {l n : ℕ}

abbrev bay (h : 1 ≤ l) := (M.spool h).special

variable (h : 1 ≤ l) (i : l ≤ n)

def tread : (M.spool (h.trans i)).Map (M.spool h) :=
  toMap _ _ (M.stair_square h i).w (M.stair_action h i)

abbrev hawse : (M.bay (h.trans i)).space ⟶ (M.bay h).space :=
  (M.tread h i).special.map

abbrev quayBay : (M.bay h).space ⟶ S.atlas l := (M.bay h).base
abbrev quayMap : (M.bay h).gd.Map (S.gd l) (M.quayBay h) := (M.bay h).baseMap
abbrev hawseMap : (M.bay (h.trans i)).gd.Map (M.bay h).gd (M.hawse h i) :=
  (M.tread h i).special.gdMap

lemma hawse_square :
    IsPullback (M.hawse h i) (M.quayBay (h.trans i)) (M.quayBay h)
      (S.forget (ENat.natCast_le_natCast.mpr i)) := by
  refine isPullback_of_app (M.tread h i).special.base ?_ ?_
  · intro A x y e q
    refine (M.spool _).foyer_injective ((M.stair_square h i).app_ext
      (congrArg (M.spool h).spIncl.app e) ?_)
    change (M.spool _).map.app x.val.1 = (M.spool _).map.app y.val.1
    rw [x.2,y.2]
    exact Prod.ext (x.val.2.property.trans y.val.2.property.symm) q
  · intro A x a e
    obtain ⟨w,u,v⟩ := (M.stair_square h i).exists_app x.val.1 ((0 : R.Coord A),a)
      (x.2.trans (Prod.ext x.val.2.property e))
    exact ⟨⟨(w, ⟨_,rfl⟩), v⟩,(M.spool _).foyer_injective u,rfl⟩

lemma hawse_arrow :
    (M.hawseMap h i).arr ≫ (M.quayMap h).arr =
      (M.quayMap (h.trans i)).arr ≫ (S.forgetMap (ENat.natCast_le_natCast.mpr i)).arr := by
  refine Eq.trans ?_ ((M.bay (h.trans i)).lowMap_arr (ENat.natCast_le_natCast.mpr i))
  exact (congrArg GD.Map.arr ((M.tread h i).special.equivariant.gd_trans
    (M.bay h).equivariant_base)).symm.trans (Reframe.Equivariant.gd_congr _ _ (M.tread h i).special.base)

lemma hawse_trans {k} (j : n ≤ k) :
    M.hawse (h.trans i) j ≫ M.hawse h i = M.hawse h (i.trans j) :=
  Space.hom_ext (fun _ x => (M.spool h).foyer_injective
    (congrArg (·.app x.val.1) (M.stair_trans h i j)))


end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
