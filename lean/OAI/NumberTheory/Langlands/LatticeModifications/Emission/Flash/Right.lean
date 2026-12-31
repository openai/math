module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash

/-!
# Flash right surjects on subobjects
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash

open Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (b : U.Branch V) (B : J → Heart)

local notation "Q" => Heart.plan V B
local notation "Z" => Heart.plan (U.bind b.over) (fun ij => B (Sigma.snd ij))

theorem right_sub_surj (X : (Q).cat) :
    Function.Surjective ((right b B).sub (X := X)) := by
  intro T
  obtain ⟨s,rfl⟩ := (Z).sub_surjective (right b B X) T
  let f i (j : J) : Sb (X.rep j) := s ⟨i,j⟩
  refine ⟨(Q).sub X (fun j => f (b.base j) j),
    ((re b).ranked_sub (fun j => (B j).C) ..).trans ((Z).sub_congr_ae _ ?_)⟩
  exact U.eventually_bind.mpr (.of_forall fun i => (b.back i).mono fun j h =>
    congrArg (fun i => f i j) h)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
