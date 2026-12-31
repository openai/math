module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Grade
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.DG.Db.IntegerStep
public import OAI.NumberTheory.Langlands.DG.Hull

/-!
# Coefficient profile
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac

open DG _root_.CategoryTheory

variable [Db.Law] [BUP.Law] [Serre.Available.{0}]
    {I : Type} (U : UFrame I) [U.CI] (H : I → Heart)

local notation "A" => fun i => Heart.C (H i)

/-- Derived step on the same sequence of coefficient categories. -/
def mint : Mint (Heart.step U H) where
  metal :=
    { C := (Db.step U A).cat
      price := Db.stepPrice U A }
  lift := Db.stepUnit U A

structure Profile : Prop where
  -- all step coefficients
  good : (mint U H).Good 1
  heart : (mint U H).lift.IsEquiv
  -- field/rank provision
  rank : (∀ i, Rich (H i)) → FullRank U H
  realized : (∀ i, Rich (H i)) →
    ∃ F : Enh (Db (Heart.step U H).C) (mint U H).metal.C,
      Db.up (Heart.step U H).C ⋙ F.h = (mint U H).up ∧
      F.h.IsEquivalence ∧ F.QFF ∧
      (DMap.mk F).Shows (Db.price _) (mint U H).metal.price 1

end OAI.NumberTheory.Langlands.LatticeModifications.Fid
