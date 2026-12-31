module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Mint
import OAI.NumberTheory.Langlands.DG.DGCat.Equiv
import OAI.NumberTheory.Langlands.DG.Db.IntegerProjective

/-!
# Earned coefficient profile
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac

open DG _root_.CategoryTheory

variable [Db.Law] [BUP.Law] [Serre.Available.{0}]
    {I : Type} (U : UFrame I) [U.CI] (H : I → Heart)

local notation "A" => fun i => Heart.C (H i)

lemma good : (mint U H).Good 1 where
  metal := ⟨Db.step_integral U A, Db.step_complete U A⟩
  exact := by
    let := (Db.step_integral U A).iMeasured
    exact (Db.step_scales U A).exact
  pos := zero_lt_one
  mass X := by
    let := (Db.step_integral U A).iMeasured
    exact ((Db.step_integral U A).iMeasured_length _).symm.trans
      ((Db.step_scales U A).len_mul _)

theorem profile : Profile U H where
  good := good U H
  heart := Db.step_equiv U A
  rank h := fullRank h
  realized h := by
    let := (Db.step_integral U A).iMeasured
    have split := Db.step_split U A (fun i => Db.split fun X _ => (h i).split)
    obtain ⟨F,e⟩ := Db.realize (Db.step_scales U A).exact
    have := Db.equiv_split split (Db.step_equiv U A) e
    refine ⟨F,e,this,F.qff,?_⟩
    exact Db.shows_realize (Db.step_integral U A) (Db.step_scales U A) zero_lt_one e

end OAI.NumberTheory.Langlands.LatticeModifications.Fid
