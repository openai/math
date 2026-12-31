module

public import OAI.NumberTheory.Langlands.LMS.Solar.Sun
public import OAI.NumberTheory.Langlands.LMS.JAPI

/-!
# The two definitions of J
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Solar

variable [JTheory.{0}] {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS C} [S.Cone]

theorem sunMap_J (R : S.Solar T) {A} (x : S A) (z : T A) :
    (R.sunMap A).J x z = R.J x z :=
  (R.laws.J_eq x z).symm

end OAI.NumberTheory.Langlands.LMS.Solar
