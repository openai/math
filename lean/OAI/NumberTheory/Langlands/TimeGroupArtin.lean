module

public import OAI.NumberTheory.Langlands.FinPlace.Prime
public import OAI.NumberTheory.Langlands.TimeGroup.Arch
public import OAI.NumberTheory.Langlands.GaloisConjugations
public import OAI.NumberTheory.Langlands.AbovePrime

/-! Total expected contact at a finite Galois level; Paper II O9. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory
open scoped ENNReal

/-- Uniform average (used for finite index types). -/
def measureAvg {ι X : Type*} [MeasurableSpace X] (μ : ι → Measure X) : Measure X :=
  (Nat.card ι : ℝ≥0∞)⁻¹ • Measure.sum μ

namespace TimeGroup

variable (K : Type) [Field K] [NumberField K]

/-- The archimedean contribution `Λ_c`: the mean over the conjugacy class. -/
def archMean : Measure (TimeGroup Gal(K/ℚ)) :=
  measureAvg fun c : conjugations K => archLambda c.val

variable [IsGalois ℚ K]

/-- Expected contribution over `p`: the mean over sectors. -/
def primeMean (p : Nat.Primes) : Measure (TimeGroup Gal(K/ℚ)) :=
  measureAvg fun v : AbovePrime K p => v.val.primeLambda

/-- The total contribution `Λ`. -/
def artinLambda : Measure (TimeGroup Gal(K/ℚ)) :=
  archMean K + Measure.sum (primeMean K)

end TimeGroup
end OAI.NumberTheory.Langlands
