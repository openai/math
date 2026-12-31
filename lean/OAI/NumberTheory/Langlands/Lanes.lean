module

public import OAI.NumberTheory.Langlands.Routes

/-! Lane reservations for the global cells, matched to actual deployments. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

def seedLane : Set ℕ := {n | n % 3 = 0}
def testLane : Set ℕ := {n | n % 3 = 1}

theorem lane_disjoint : Disjoint seedLane testLane := by
  refine Set.disjoint_left.mpr ?_
  intro n h k
  change n % 3 = 0 at h
  change n % 3 = 1 at k
  omega

theorem seedLane_infinite : seedLane.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  exact fun n => ⟨3 * n + 3, show (3 * n + 3) % 3 = 0 by omega, by omega⟩

theorem testLane_infinite : testLane.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  exact fun n => ⟨3 * n + 1, show (3 * n + 1) % 3 = 1 by omega, by omega⟩

theorem lane_spare_infinite : (seedLane ∪ testLane)ᶜ.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  refine fun n => ⟨3 * n + 2, ?_, by omega⟩
  change ¬ ((3 * n + 2) % 3 = 0 ∨ (3 * n + 2) % 3 = 1)
  omega

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.Store.Routes

open LatticeModifications

variable {S : Store} (R : S.Routes)

theorem seedBank : S.Bank (R.place seedLane) :=
  R.bank seedLane_infinite.nonempty

theorem testBank : S.Bank (R.place testLane) :=
  R.bank testLane_infinite.nonempty

theorem seed_test : Disjoint (R.place seedLane) (R.place testLane) :=
  R.disjoint lane_disjoint

theorem spareBank : S.Bank (R.place seedLane ⊔ R.place testLane)ᶜ := by
  rw [← R.union, ← R.compl]
  exact R.bank lane_spare_infinite.nonempty

end OAI.NumberTheory.Langlands.Store.Routes
