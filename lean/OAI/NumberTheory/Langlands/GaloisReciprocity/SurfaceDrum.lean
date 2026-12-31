module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.Bare
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
public import OAI.NumberTheory.Langlands.ScoreSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Age flags

Age is scored with a minus sign: an age flag lies in [−1,0].
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open MeasureTheory

variable {S : Static} {A : Alphabet}

/-- Uniform law on [−1,0]. -/
def ageLaw : Measure ℝ :=
  volume.restrict (Set.Ioc (-1 : ℝ) 0)

namespace Screen

variable (X : Screen S)

/-- Flag from bare port. -/
def Bare (r : X.Flag A) : Prop :=
  ∃ t : X.Flag finiteKit.unit, X.run (.bare A) t = r

/-- Age-like flag. -/
structure IsAge (r : X.Flag A) : Prop where
  bare : X.Bare r
  rk_ge (t : ℝ) :
    rk (r.ge t) = X.rank * max (min (-t) 1) 0

/-! Important special case: `Surface.layer` uses `depth` for the age
flag of a slot. -/

/-- Layer cut: use an age flag `r`, with depth table `d`. -/
def depth (r : X.Flag A) (d : S.Flag A) : X.Cut A :=
  (r + X.play d).ge 0

end Screen

end OAI.NumberTheory.Langlands.GaloisReciprocity
