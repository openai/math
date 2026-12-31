module

public import OAI.NumberTheory.Langlands.OC.SmithFactors
public import OAI.NumberTheory.Langlands.OC.ThinFactor

/-!
Smith elementary divisors give standard diagonal.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


variable {s : Scale} {X Y : Space s} {K : Type} [NormedField K] [IsUltrametricDist K]

variable {A : Mat X Y K} (f : ∀ i, SmithFactors (A i))

def smithSpace : Space s where
  grade := X.grade
  basis i := Fin (f i).r
  bound := by
    obtain ⟨C,h⟩ := X.bound
    refine ⟨C, ?_⟩
    filter_upwards [h] with i hi
    simp only [Fintype.card_fin, ← (f i).rank]
    exact (Matrix.rank_le_card_width _).trans hi

def smithRods : Rods (smithSpace f) K := fun i ↦ (f i).d

theorem stdDiag_smith : StdDiag A (smithRods f) := by
  refine .ofThin rfl fun i ↦ ?_
  have e : Rods.diag (smithRods f) i = Matrix.diagonal (f i).d :=
    @Rods.diag_coord _ _ _ _ (smithRods f) i (inferInstance : DecidableEq (Fin (f i).r))
  rw [e]
  constructor
  · exact ⟨_, _, (f i).S.bound, fun j k ↦ (f i).T.bound k j, (f i).eqn.symm⟩
  · obtain ⟨Q,P,q,p,h⟩ := (f i).back
    exact ⟨_,_,q,p,h.symm⟩

end OAI.NumberTheory.Langlands.OC
