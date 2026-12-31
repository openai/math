module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Piece
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Conclusion of the winding cost bound for one band

The error budget in `CostBound` is **uniform** in the clipping bound
`T`. We state a one-sided integral bound sufficient for winding
applications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open _root_.MeasureTheory ArithmeticIntersections
open scoped ENNReal

/-- One-sided integral bound, with scalar baseline `H`. -/
structure IntegralBound (D : ℝ) (H : ℝ≥0∞) (h : ℝ → ℝ≥0∞) : Prop where
  full_fin : H ≠ ⊤
  fin (z : ℝ) : h z ≠ ⊤
  integrable (s t : ℝ) :
    IntervalIntegrable (fun z => (h z).toReal) volume s t
  bound (T : ℝ) (hT : 0 ≤ T) :
    (∫ z in (-T)..T, (h z).toReal) ≤ T * H.toReal + D

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [BorelSpace G]
  {R : Arith} [R.Coherent] {L : ℝ}

/-- Cost bound at a band. The scalar baseline is the height of the
slot through age `a`. Tape parameters `w` (width) and `r` (rank
multiplier). `q` is the log-size ratio, `c` a positive constant in
the error bounds. -/
structure CostBound (X Y : R.Bundle) (slot : Profile G → X.Cut) (I : FBand L)
    (C : Set G) (M : G → Score2 Y.Cut) (a κ w r q c : ℝ) : Prop where
  scalar : let f := Profile.colored I.lo I.hi C a
           |(X.height (slot f)).toReal - r * w * f.moment| ≤
             c * r * I.lower * a^2 * I.len * Real.log (2 / I.len)
  winding : IntegralBound
    (c * r * I.lower * a^2 * I.len * ((1+κ) * Real.log (2 / I.len) + q / κ))
    (X.height (slot (.colored I.lo I.hi C a)))
    (fun z => (X.tensor Y).height (wind X Y slot I C M a κ z))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
