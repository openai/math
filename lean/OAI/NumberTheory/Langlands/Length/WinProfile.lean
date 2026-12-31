module

public import OAI.NumberTheory.Langlands.TailProj
public import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.NumberTheory.Langlands.Length.Profile

/-!
# Profile of a formal bundle window
-/

public section

namespace OAI.NumberTheory.Langlands.Length

open Depths

variable {C : Ac} [Abel C] [TauDepth C] (ℓ : Length C ℝ)

theorem h_win (A : FB C) (d t : ℝ) :
    ℓ.h (win d A) t = max (min t d) 0 * ℓ (win 1 A) := by
  rcases le_total t d with h|h
  · rw [(tailProj_down A h).h_eq ℓ, min_eq_left h]
    exact ℓ.win_eq A t
  · rw [ℓ.h_killed ((killed_win _ _).mono h), min_eq_right h]
    exact ℓ.win_eq A d

theorem flat_win (A : FB C) (d : ℝ) : ℓ.Flat d (win d A) :=
  ⟨killed_win d A, _, ℓ.h_win A d⟩

theorem profile_win [ℓ.DepthBounded] (A : FB C) (d t : ℝ) :
    ℓ.profile (win d A) t = if max t 0 < d then ℓ (win 1 A) else 0 :=
  ℓ.profile_of_linear (ℓ.h_win A d) t

end OAI.NumberTheory.Langlands.Length
