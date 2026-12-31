module

public import Mathlib.Analysis.Meromorphic.Order
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cellular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectrum.ZetaMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureEarly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarChange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial

/-!
# The scalar mode as line zero counts (§25.2)
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open ArithmeticIntersections _root_.MeasureTheory
open scoped Real ENNReal

variable {L : Lab}
variable {E : (TimeGroup L.G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes}
  {Λ : Quarters → Measure (L.G × L.G)}
  {M : Mode L → Measure ℝ} {R : Mode L → ℝ → ℝ}

theorem Release.scalar_zeta (h : Release E S Λ M R) :
    R .scalar = scalarResidual S ∧
    0 ∉ (M .scalar).support ∧
    (∀ t : ℝ, ∃ n : ℕ, meromorphicOrderAt riemannZeta (1 / 2 + Complex.I * t) = (n : ℤ) ∧
      M .scalar {t} = ENNReal.ofReal (2 * π) * n) := by
  obtain ⟨b, v⟩ := h.residual .scalar
  have q := First.spectrum ⊥
  have hs := q.scalar_one.change q.sparse v.sparse
  obtain ⟨hm, hr⟩ := (h.pair .scalar).unique (hs.to_pair v.sparse)
  rw [hm]
  exact ⟨hr, hs.gap, q.zeta_mass⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
