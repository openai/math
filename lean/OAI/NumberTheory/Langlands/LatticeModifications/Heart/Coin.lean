module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Tails
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.DG.Db.IntegerStep

/-!
# Coins via Db

Two canonical mints. The second always provides the required
completeness as a bounded ultraproduct. The first applies whenever
Db already has a complete price, particularly for a rank step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart
open DG

variable [Db.Law]

section
variable (A : Heart)

abbrev coin : Mint A where
  metal := ⟨Db A.C,Db.price A.C⟩
  lift := Db.unit _

lemma tails (h : (Db.price A.C).Complete) : A.coin.Tails where
  equiv := Db.unit_equiv _
  metal := ⟨Db.integral _,h⟩
  exact := Db.unit_exact _
  pos := one_pos
  mass _ := (Db.up_mass _ _).trans (one_mul _).symm

end

variable {I : Type} (U : UFrame I) [U.CI] (A : I → Heart) [Serre.Available.{0}] [BUP.Law]
local notation "S" => fun i => Heart.C (A i)

abbrev stepCoin : Mint (step U A) where
  metal := ⟨(Db.step U S).cat,Db.stepPrice U S⟩
  lift := Db.stepUnit U S

lemma stepTails : (stepCoin U A).Tails := by
  let := (Db.step_integral U S).iMeasured
  have e := Db.step_scales U S
  refine ⟨⟨⟨Db.step_integral U S, Db.step_complete U S⟩,e.exact,one_pos,?_⟩,
    Db.step_equiv U S⟩
  intro x
  exact ((Db.step_integral U S).iMeasured_length _).symm.trans (e.len_mul x)

end OAI.NumberTheory.Langlands.LatticeModifications.Heart

