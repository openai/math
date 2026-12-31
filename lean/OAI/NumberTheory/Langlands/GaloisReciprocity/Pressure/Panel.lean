module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Fold
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TupleLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Arithmetic bills on an entropy panel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticIntersections

structure Panel (R : Arith) [R.Coherent] (S : OpenSubgroup (AbsGal ℚ)) where
  E : R.Bundle
  raw : S → Score E.Cut

variable {S : OpenSubgroup (AbsGal ℚ)}

namespace Panel

variable {R : Arith} [R.Coherent] (P : Panel R S)
variable (A : R.Bundle) (slot : Mixed.Spool A) (F : GField)
variable {I : Type}

/-- Tuple of generic slits by marker score. -/
def slits (s : Fold S I) (y : I → ℝ → ℝ) : I → (A.tensor P.E).Cut :=
  fun i => ⨆ t, (Sb.pair A.gen P.E.gen).rect
    (slot F (s.leg F i (y i t))) ((P.raw (s.g i)).ge t)

variable {u : R.Place} (sp : Arith.Specialization u) [Fintype I]

def bill : Bill S I :=
  fun s y => sp.loss (A.tensor P.E) (P.slits A slot F s y)

def evalBill (e : u.Eval) : Bill S I :=
  fun s y => sp.evalLoss e (A.tensor P.E) (P.slits A slot F s y)

end Panel


/-- Use bills of the aggregate place of one rational prime.
The parameter `v` matters via `v.p` (and in the estimate via
`pdiff`, independent of choice). -/
def panelCosts (B : Base) [B.R.Coherent] (H : Mixed.Spindle B.R)
    (passive : ℕ → ℕ → Panel B.R S) : Allowed S :=
  fun n M F v w _ _ K =>
    K = (passive n M).bill (H.X w) (H.slot w) F (B.prime v.p).canSpec

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
