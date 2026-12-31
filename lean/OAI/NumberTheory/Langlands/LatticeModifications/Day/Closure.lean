module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Spine
import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Existence
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter ArithmeticIntersections Arith
open scoped AG.Concrete Concrete

variable [DayKit] {F : Type} [Field F] [NumberField F]
  {A : Day → Prop}

/-- Fix the palace deployment. -/
theorem arrive_at
    (h : ∀ᶠ t in Day.daytime, A t)
    {S : FieldSetup F} (hd : 0 < S.clock.totalDim) (W : Palace S) [W.Excellent] :
    ∃ r d, A ⟨F, S, W, hd, r, d⟩ := by
  let := Wall.Reservoir.wellspring_neBot
  obtain ⟨r, hr⟩ := (Day.eventually_iff.mp h).exists
  exact ⟨r, (hr F S W hd).exists⟩

/-- Choose arithmetic at a given base and tower. -/
theorem arrive
    (h : ∀ᶠ t in Day.daytime, A t)
    (S : FieldSetup F) (hd : 0 < S.clock.totalDim)
    (B : Base) [B.Valid] (T : PlaceTower) :
    ∃ (W : Palace S) (_ex : W.Excellent) (r : Wall.Reservoir) (d : Daylight S),
      W.B = B ∧ W.P = T ∧ A ⟨F, S, W, hd, r, d⟩ := by
  obtain ⟨W, hB, hT, hW⟩ := Palace.exists_excellent S B T
  obtain ⟨r, d, a⟩ := arrive_at h hd W
  exact ⟨W, hW, r, d, hB, hT, a⟩

/-- Choose arithmetic. -/
theorem arrive_any
    (h : ∀ᶠ t in Day.daytime, A t)
    (S : FieldSetup F) (hd : 0 < S.clock.totalDim) :
    ∃ (W : Palace S) (_ex : W.Excellent) (r : Wall.Reservoir) (d : Daylight S),
      A ⟨F, S, W, hd, r, d⟩ := by
  obtain ⟨W, hW⟩ := Palace.existence S
  exact ⟨W, hW, arrive_at h hd W⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
