module

public import OAI.NumberTheory.Langlands.Sealed
public import OAI.NumberTheory.Langlands.PeriodCost
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.AtV
public import OAI.NumberTheory.Langlands.DG.Underlying
import OAI.NumberTheory.Langlands.DG.DMapH
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.MassBasic

/-! # Enhanced period costs

For an enhanced transformation between displays, in addition to cut
monotonicity and triangle subadditivity, cone cost is invariant under
shifts. Thus a "fee."
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits DG

variable {C D : DGCat.{0}} [Stable C] [Stable D] {F G : Enh C D} {X Y : C.Obj}

private lemma susp_square (s : F ⟶ G) (h : C.triCat.susp X Y) :
    ∃ (a : F.ob Y ≅ D.S.obj (F.ob X)) (b : G.ob Y ≅ D.S.obj (G.ob X)),
      atV s Y ≫ b.hom = a.hom ≫ D.S.map (atV s X) := by
  obtain ⟨e⟩ := h.iso (C.susp_S X)
  refine ⟨F.h.mapIso e ≪≫ asIso (F.shiftMap 1 X),
    G.h.mapIso e ≪≫ asIso (G.shiftMap 1 X), ?_⟩
  have z : atV s Y ≫ G.h.map e.hom = F.h.map e.hom ≫ atV s (C.S.obj X) :=
    ((natH s).naturality _).symm
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [← Category.assoc, z, Category.assoc, Category.assoc]
  exact congrArg _ (DGCat.Obj.shift_trans s 1 X)

lemma DG.atV_susp_zero_iff (s : F ⟶ G) (h : C.triCat.susp X Y) :
    atV s Y = 0 ↔ atV s X = 0 := by
  obtain ⟨a,b,e⟩ := susp_square s h
  rw [← cancel_mono b.hom, zero_comp, e, ← comp_zero (f := a.hom), cancel_epi,
    ← D.S.map_zero]
  exact D.S.map_injective.eq_iff

lemma Price.cost_atV_susp (Q : Price D.triCat) (s : F ⟶ G) (h : C.triCat.susp X Y) :
    Q.cost (atV s Y) = Q.cost (atV s X) := by
  obtain ⟨a,b,e⟩ := susp_square s h
  rw [← Q.cost_comp_iso _ b.hom, e, Q.cost_iso_comp]
  obtain ⟨_, _, t⟩ := D.triCat.cone (atV s X)
  exact (Q.cost_eq ((D.shiftF 1).exact t)).trans
    ((Q.mass_susp (D.susp_S _)).trans (Q.cost_eq t).symm)

open scoped ZeroObject in
lemma Price.Display.fee_atV {P : Price C.triCat} {Q : Price D.triCat}
    (hf : P.Display Q F.h) (hg : P.Display Q G.h) (s : F ⟶ G) :
    P.Fee (fun X => Q.cost (atV s X)) where
  zero := by
    let e := (hf.exact.isZero (isZero_zero _)).iso (hg.exact.isZero (isZero_zero _))
    have he : atV s 0 = e.hom := (hf.exact.isZero (isZero_zero _)).eq_of_src _ _
    rw [he]
    exact Q.cost_isIso _
  susp := fun _ _ => Q.cost_atV_susp s
  ext := fun _ _ _ => hf.cost_app_tri hg (natH s)
  cut := fun _ _ _ _ => hf.cost_app_cut hg (natH s)

end OAI.NumberTheory.Langlands
