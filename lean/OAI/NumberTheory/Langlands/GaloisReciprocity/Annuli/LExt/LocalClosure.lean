module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Laws
import OAI.NumberTheory.Langlands.Ram.GaloisSize
import OAI.NumberTheory.Langlands.Ram.PairGenerator
import OAI.NumberTheory.Langlands.Ram.Projection
import OAI.NumberTheory.Langlands.Ram.ProjectionPlus
import OAI.NumberTheory.Langlands.Ram.BigJump

/-!
# Local-field closure

Uses ramification foundations.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt

theorem theory (p : ℕ) [Fact p.Prime] : Theory p := by
  refine ⟨?_, fun K _ => Ram.map_upper ℚ_[p] K _, fun K _ => Ram.map_upperPlus ℚ_[p] K _, ?_, ?_⟩
  · intro K c hc
    rw [finsum_eq_sum_of_fintype]
    exact Ram.sum_clip_contact ℚ_[p] K hc
  · intro c hc N
    have h : 0 < (c : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hc)
    have := Ram.exists_big_jump ℚ_[p] _ h N
    push_cast at this
    exact this
  · intro K π hp i hi
    symm
    apply Ram.contact_unif _ hp
    rwa [← Ram.upperPlus_of_neg _ _ (show (0:ℝ)-1 < 0 by norm_num)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt
