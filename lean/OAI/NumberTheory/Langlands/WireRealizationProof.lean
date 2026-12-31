module

public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.RealizationRank
public import OAI.NumberTheory.Langlands.TensorDense
import OAI.NumberTheory.Langlands.DenseMeasure
import OAI.NumberTheory.Langlands.TensorPP.PPDesc
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.WireSys.Interchange
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Wire realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac


universe u

variable {C D : Ac.{u}} [Tensor C]

private lemma interchange {P Q : RawPP C} {T : TensorPP P} {V : TensorPP Q}
    {f : P.Hom Q} (hc : T.Compat V f) (hs : f.Surjective) (ht : T.Interchange) :
    V.Interchange := by
  intro X Y Z g p q
  obtain ⟨p,rfl⟩ := hs p
  obtain ⟨q,rfl⟩ := hs q
  rw [← hc.rect, ← f.app_map, ← f.app_map, ← hc.rect, ht]

theorem WireSys.upgrade_realization [TensorRealization.{u}] [Abel D] [Measured D]
    (S : WireSys C) [S.Independent] (F : AF C D) (R : S.Realization F)
    (h : R.Isometric) :
    ∃ (_ : Tensor D) (_ : TensorMeasured D) (m : F.Monoidal),
      S.ten.Compat m.promote.wireSys.ten R.hom := by
  obtain ⟨T,ht⟩ := S.ten.exists_desc R.hom R.surj (by
    intro Y X p q he
    rw [R.inj he])
  obtain ⟨_,_,m,hm⟩ := TensorRealization.exists_tensor R.dense T
    (Langlands.interchange ht R.surj S.interchange)
  have hc : S.ten.Compat ((TensorPP.ofCategory D).pull m.promote) R.hom :=
    fun Y _ p => (ht Y p).trans (hm Y _)
  have len_eq {X} (p : S.pred X) : (len D).sb (R.hom p) = rk p := h p
  have hD : TensorMeasured D := by
    refine TFun.tensorMeasured m.promote R.dense ?_ ?_
    · rw [← Length.sb_top]
      exact (congrArg (len D).sb R.hom.app_top.symm).trans ((h _).trans S.len_unit)
    · intro X Y p q
      obtain ⟨p,rfl⟩ := R.surj p
      obtain ⟨q,rfl⟩ := R.surj q
      rw [← hc.rect, len_eq, len_eq, len_eq, S.rk_rect]
  exact ⟨_, hD, m, hc⟩

theorem hasWireRealizations [TensorRealization.{u}] [HasRealizations.{u}] :
    HasWireRealizations.{u} where
  exists_wire_realization S _ := by
    obtain ⟨D,_,_,F,R,h⟩ := S.exists_measured_realization
    obtain ⟨_,_,m,hm⟩ := S.upgrade_realization F R h
    exact ⟨D,_,_,_,_,m.promote,⟨R.hom,hm,h⟩,R.dense,R.surj⟩

end OAI.NumberTheory.Langlands
