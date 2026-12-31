module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Season

/-! # Lower bound on widths in loose tests -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull
open PIT Supply Impeller FullTest Filter

variable {I : Type} {x y : Qty} {d : ℚ}

public lemma loose_bound {M : Machine I} {s : Station I} {m} {a : Batch M.N}
    (t : Twinkle s (asReal y) m a)
    (f : Floor s.F true d x y) :
    ∀ᶠ i in s.U.f, ∀ j, x ≤ (word ((a i).term j)).width := by
  have k : ∀ᶠ i in s.U.f, ∀ c ∈ s.F, ∀ j, x c ≤ (word ((a i).term j)).width c := by
    refine (eventually_all_finset _).mpr fun c _ => ?_
    rcases le_or_gt (y c) 0 with n|p
    · exact t.terms.mono fun _ u j =>
        ((f.lower c).trans n).trans ((u j).2.2.1 c)
    · have g : (x c : ℝ) < y c := by exact_mod_cast f.gap rfl c p
      filter_upwards [t.widths c _ (sub_pos.mpr g)] with i l j
      have b := (abs_lt.mp (l j)).1
      unfold Tokens.widthR asReal at b
      exact_mod_cast (by linarith :
        (x c : ℝ) ≤ ((word ((a i).term j)).width c : ℝ))
  filter_upwards [k,t.terms] with i l u j c
  by_cases h : c ∈ s.F
  · exact l c h j
  rw [f.white.supports c h]
  exact (u j).2.2.1 c

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
