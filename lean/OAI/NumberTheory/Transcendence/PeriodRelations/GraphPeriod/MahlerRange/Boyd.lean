module

public import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange.Lalin

/-!
# Elementary properties of the range

Including Boyd's closure theorem.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange

class Boyd : Prop where
  first : measures 0 ⊂ measures 1
  closure (d : ℕ) : measures d ⊆ closure (measures 1)
  exact_vars {d : ℕ} {x : ℝ} (hx : x ∈ measures d) :
    ∃ p : LPoly qbar d, Ordinary p ∧ p ≠ 0 ∧ x = Real.exp (malog p) ∧
      ∀ i, ∃ e ∈ p.coeff.support, 0 < e i

lemma measures_mono : Monotone measures := by
  rintro _ _ h x ⟨n,hn,hp⟩
  exact ⟨n, hn.trans h, hp⟩

/-- Algebra basics of the family. -/
class Family : Prop where
  ordinary (j : ℕ) : Ordinary (lalin j)
  nonzero (j : ℕ) : lalin j ≠ 0

end OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange
