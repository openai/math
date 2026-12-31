module

public import OAI.NumberTheory.Langlands.PrimePhaseSpace

/-! # Positive measure of phases -/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (G) (p : Nat.Primes)

instance : NeZero (phaseMeasure G p) :=
  ⟨Measure.measure_univ_ne_zero.mp (by simp [(logPrime_pos p).not_ge])⟩

instance : NeZero (legMeasure G p) :=
  ⟨Measure.measure_univ_ne_zero.mp (by
    rw [legMeasure, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [(logPrime_pos p).not_ge])⟩

end OAI.NumberTheory.Langlands
