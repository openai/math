module

public import OAI.NumberTheory.Langlands.PhaseData.RegularDefs

/-!
# Inequalities for per-label contact budgets
-/

public section

namespace OAI.NumberTheory.Langlands.PhaseData

variable {G : Type*} {P : PhaseData G} {S T : Finset G} {b c : ℝ}

theorem ContactLE.mono (h : P.ContactLE S b) (hb : b ≤ c) : P.ContactLE S c :=
  fun x hx => (h x hx).trans hb

theorem ContactLE.nonneg (h : P.ContactLE S b) (hP : P.Valid) (hS : S.Nonempty) :
    0 ≤ b := by
  obtain ⟨x, hx⟩ := hS
  exact (Finset.sum_nonneg (fun y _ => hP.contact_nonneg x y)).trans (h x hx)

theorem ContactLE.subset (h : P.ContactLE S b) (hP : P.Valid) (hT : T ⊆ S) :
    P.ContactLE T b :=
  fun x hx => le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hT (fun y _ _ => hP.contact_nonneg x y))
    (h x (hT hx))

end OAI.NumberTheory.Langlands.PhaseData
