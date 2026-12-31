module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip

/-! Collecting finitely many local witnesses -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope

open Exchange
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Slip K}

/-- Gather finitely many locally true statements. -/
theorem gather {ι : Type} [Finite ι] (P : ι → (Y : Slip K) → (X →ₐ[K] Y) → Prop)
    (localize : ∀ i Y f, Slip.Locally Y (fun Z g => P i Z (g.comp f)))
    (persist : ∀ i Y f, P i Y f → ∀ (Z : Slip K) (g : Y →ₐ[K] Z), P i Z (g.comp f)) :
    X.Locally fun Y f => ∀ i, P i Y f := by
  classical
  have key (s : Finset ι) : X.Locally fun Y f => ∀ i ∈ s, P i Y f := by
    induction s using Finset.induction with
    | empty => exact .self (by simp)
    | @insert i s _ ih =>
      refine ih.bind fun Y f hf => (localize i Y f).mono fun Z g hg j hj => ?_
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hg
      exact persist j Y f (hf j hj) Z g
  cases nonempty_fintype ι
  simpa using key Finset.univ
