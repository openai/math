module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin

/-! # Stacking coins -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {I : Type} (U : UFrame I) [U.CI] [Serre.Available.{0}] [Db.Law] [BUP.Law]
variable (A : I → Heart)
local notation "Y" => fun i => Heart.coin (A i)
local notation "S" => fun i => Heart.C (A i)
local notation "Z" => Heart.stepCoin U A
local notation "b" => Db.stepBend U S

/-- Stack of coins is a pile, lift is step unit. -/
abbrev stack : Mint.Pile U Y where lift := (Z).lift

lemma stack_valid : (stack U A).Valid where
  good := (Heart.stepTails ..).toGood
  record := by
    refine ⟨fun x => ((b).lift x).2, fun x => .refl _, ?_⟩
    intro x y f
    erw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
    exact (b).bridge_map x y f


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
