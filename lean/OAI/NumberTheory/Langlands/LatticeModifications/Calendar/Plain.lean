module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calendar.Charges
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
Positive expenditures
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calendar

open Supply Filter
open scoped Topology

open Touchdown

theorem plain_fee {F : Face} {A : Tokens} (h : A.Plain) (k : F.supports A.width) :
    fee A = (∑ c ∈ F, (A.width c : ℝ)) := by
  simp only [Tokens.width,Rat.cast_sum]
  rw [fee,Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  cases e : t.kind with
  | mark =>
    simp [Token.width_of_mark e,cost,e]
  | dust => exact (h t ht _ e).elim
  | step j =>
    have p : (t.slot,j) ∈ F := by
      by_contra m
      have : t.width (t.slot,j) ≤ A.width (t.slot,j) :=
        Finset.single_le_sum (f := fun u : Token => u.width (t.slot,j))
          (fun u v => Token.width_nonneg (h u v) _) ht
      rw [k _ m,Token.width_of_step e,ite_eq_left rfl] at this
      exact (not_lt_of_ge this) (by unfold mesh; positivity)
    simp [Token.width_of_step e,apply_ite (fun x : ℚ => (x:ℝ)),p,cost,e]

variable {I : Type} {U : UFrame I} {A : I → Tokens} {F : Face}
    {n : I → ℕ} {x : Col → ℚ}

theorem under_plain (g : Tendsto n U.f atTop)
    (w : HasWidth U F A x) (h : ∀ᶠ i in U.f, (A i).Plain) :
    Under U n (fun i => fee (A i)) := by
  apply Under.bounded (c := ∑ c ∈ F, ((x c + 1 : ℚ) : ℝ)) g
  have k : ∀ᶠ i in U.f, ∀ c ∈ F, (A i).width c ≤ x c + 1 :=
    (eventually_all_finset _).mpr fun c _ =>
      (tendsto_pi_nhds.mp w.tendsto c).eventually (ge_mem_nhds (by simp))
  filter_upwards [h,w.current,k] with i p u v
  exact ⟨fee_nonneg _,(plain_fee p u).le.trans (Finset.sum_le_sum fun c b =>
    Rat.cast_le.mpr (v c b))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Calendar
