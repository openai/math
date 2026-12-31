module

public import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

/-!
# Left continuity of a directed aggregate

An elementary lemma about rank distances in limit, used at a fixed tier.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anther
open Filter

variable {I M J : Type*} {U : Filter I} {u : I → ℝ}
  {α : I → Type*} [∀ i, Lattice (α i)] [∀ i, OrderBot (α i)] [∀ i, Ranked (α i)]
  {x x' : M → ∀ i, α i} {v v' : ∀ i, α i}

/-- Limit join with actual containment of each summand eventually. -/
structure LimitSum (U : Filter I) (u : I → ℝ)
    (x : M → ∀ i, α i) (v : ∀ i, α i) : Prop where
  sub (m : M) : ∀ᶠ i in U, x m i ≤ v i
  fills (ε : ℝ) : 0 < ε → ∃ R : Finset M, ∀ᶠ i in U,
    gap (v i) (R.sup fun m => x m i) / u i < ε

namespace LimitSum

open Combinatorics.Langlands

lemma test (hu : ∀ i, 0 < u i) (h : LimitSum U u x v) (ε : ℝ) (pe : 0 < ε) :
    ∃ R : Finset M, ∃ δ : ℝ, 0 < δ ∧
      ∀ {x' v'}, LimitSum U u x' v' →
        (∀ m ∈ R, ∀ᶠ i in U, gap (x m i) (x' m i) / u i < δ) →
        ∀ᶠ i in U, gap (v i) (v' i) / u i < ε := by
  obtain ⟨R, fills⟩ := h.fills _ (half_pos pe)
  let δ := (ε/2)/(R.card+1)
  have pos : 0 < δ := by unfold δ; positivity
  refine ⟨R,δ,pos,?_⟩
  intro x' v' h' test
  filter_upwards [fills, (eventually_all_finset R).mpr fun m hm => (test m hm).and (h'.sub m)]
    with i f pass
  let r := R.sup fun m => x m i
  have cost : gap r (v' i) / u i ≤ ε/2 := calc
    _ ≤ (∑ m ∈ R, gap (x m i) (v' i)) / u i :=
      div_le_div_of_nonneg_right (gap_sup_left ..) (hu i).le
    _ ≤ ∑ _ ∈ R, δ := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun m hm => ?_
      exact (div_le_div_of_nonneg_right (gap_anti_right (pass m hm).2 _) (hu i).le).trans
        (pass m hm).1.le
    _ = R.card * δ := by simp
    _ ≤ (R.card+1) * δ := by linarith
    _ ≤ _ := (le_div_iff₀' (by positivity)).mp le_rfl
  refine lt_of_le_of_lt
    (div_le_div_of_nonneg_right (gap_triangle _ r _) (hu i).le) ?_
  rw [add_div]
  exact (add_lt_add_of_lt_of_le f cost).trans_eq (add_halves ε)

lemma left (hu : ∀ i, 0 < u i) (h : LimitSum U u x v) {L : Filter J}
    {x' : J → M → ∀ i, α i} {v' : J → ∀ i, α i}
    (h' : ∀ᶠ j in L, LimitSum U u (x' j) (v' j))
    (under : ∀ᶠ j in L, ∀ m ε, 0 < ε →
      ∀ᶠ i in U, gap (x' j m i) (x m i) / u i < ε)
    (close : ∀ m ε, 0 < ε →
      ∀ᶠ j in L, ∀ᶠ i in U, gap (x m i) (x' j m i) / u i < ε)
    (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ j in L, ∀ᶠ i in U, rdist (v i) (v' j i) / u i < ε := by
  obtain ⟨R,δ,pos,test⟩ := h.test hu _ (half_pos pe)
  filter_upwards [h', under, (eventually_all_finset R).mpr fun m _ => close m δ pos]
    with j h' under pass
  obtain ⟨_,η,p,test'⟩ := h'.test hu _ (half_pos pe)
  filter_upwards [test h' pass, test' h (fun m _ => under m η p)] with i a b
  rw [rdist, add_div]
  exact (add_lt_add a b).trans_eq (add_halves ε)

end LimitSum
end OAI.NumberTheory.Langlands.LatticeModifications.Anther
