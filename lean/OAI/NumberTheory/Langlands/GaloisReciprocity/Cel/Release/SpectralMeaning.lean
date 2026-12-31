module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cellular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro.Line
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique

/-!
# Cell formula on real Schwartz tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open ArithmeticIntersections _root_.MeasureTheory
open scoped ENNReal

variable {L : Lab}


variable {E : (TimeGroup L.G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes}
  {Λ : Quarters → Measure (L.G × L.G)}
  {M : Mode L → Measure ℝ} {R : Mode L → ℝ → ℝ}

/-- Tempered signed measure M − Rdt represents MS prescription. -/
theorem Release.extension (h : Release E S Λ M R) (i : Mode L) :
    Intro.Extends (Intro.prescription S i.offset (fun q => i.coeff (Λ q)))
      (M i + weightMeasure volume (fun t => -R i t))
      (weightMeasure volume (R i)) :=
  Intro.extends_of_signed (h.pair i).signed

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
