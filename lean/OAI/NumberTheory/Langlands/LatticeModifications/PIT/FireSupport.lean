module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-! # Supports pass to raw wire evaluations -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I : Type} (M : Machine I) (i : I) {t : (M.bench i).S.Region}

private theorem sum_support {X Y : M.N i} {ι : Type} [Fintype ι]
    {f : ι → (M.bench i).Arr X Y} (h : ∀ j, (M.bench i).s.Supports t (f j)) :
    (M.bench i).s.Supports t (∑ j, f j) := by
  classical
  suffices ∀ s : Finset ι, (M.bench i).s.Supports t (∑ j ∈ s, f j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact (M.bench i).s.supports_zero ..
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (h j).add ih

theorem Machine.supports_fire {p q} (f : Mat (M.R i) (M.bench i).A p q)
    (h : ∀ j k, (M.bench i).s.Supports t (f.at j k).arr) :
    (M.bench i).s.Supports t (M.fire i f) :=
  sum_support M i fun j => sum_support M i fun k =>
    ((M.bench i).s.supports_passive _ _).seq
    ((((h j k).wr _).seq ((M.bench i).s.supports_passive _ _)).seq
      ((M.bench i).s.supports_passive _ _))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
