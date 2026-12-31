module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Theorem
import OAI.NumberTheory.Langlands.PlacesRational

/-! A counting bound. -/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

private theorem q_pos (v : FinPlace ℚ) : 0 < (v.q : ℝ) := (PNT.ideals ℚ).pos v

theorem card_through (B : ℝ) (hB : 0 ≤ B) :
    (((PNT.ideals ℚ).through B).card : ℝ) ≤ B := by
  suffices ((PNT.ideals ℚ).through B).card ≤ (Finset.Ioc 0 ⌊B⌋₊).card by
    simp only [Nat.card_Ioc, Nat.sub_zero] at this
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hB)
  refine Finset.card_le_card_of_injOn FinPlace.q ?_ ?_
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_Ioc, Nat.le_floor_iff hB]
    exact ⟨by exact_mod_cast q_pos v, (PNT.Size.mem_through ..).mp hv⟩
  · intro v _ w _ h
    rw [FinPlace.q_rat, FinPlace.q_rat] at h
    exact FinPlace.p_injective (Subtype.ext h)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
