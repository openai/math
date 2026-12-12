module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop

/-!
# Supplement on product tails and crop
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand

class FactorFact : Prop where
  extra_both [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B C D : DigitBand ι} (h : D ≤ C) (k : C ≤ B)
      (lo : A (Labels (B.low C.lo))) (hi : A (Labels (B.high C.hi)))
      (x : A (Labels C)) :
    crop (h.trans k) ((B.cut C.lo).splice lo ((finish k).splice x hi)) = crop h x
  splice_steps [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B X Y : DigitBand ι} (p : B.Parts X Y) (t : Therm) (c : ι → ℤ) :
    p.splice (X.steps A t c) (Y.steps A t c) = B.steps A t c
  splice_anchor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      {B X Y : DigitBand ι} (p : B.Parts X Y) (s : ℝ) :
    p.splice (A.anchor _ s) (A.anchor _ s) = A.anchor _ s
  cold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      (B : DigitBand ι) (t : Therm) {c : ι → ℤ} (h : ∀ i, (B.high c i).len = 0) :
    B.steps A t c = A.anchor _ t.l
  hot [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
      (B : DigitBand ι) (t : Therm) {c : ι → ℤ} (h : ∀ i, (B.low c i).len = 0) :
    B.steps A t c = A.anchor _ t.u

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand
