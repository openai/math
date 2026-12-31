module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CharacterLaw.Character
public import OAI.NumberTheory.Langlands.MotionReg
public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Limit
public import OAI.NumberTheory.Langlands.AbsoluteIndices

/-!
# Local regularized trace formulas (P3 §27)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.NumberField TimeGroup ArithmeticGeometry.Langlands.ArchKernel
open scoped ContDiff ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

section

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (E : URep.Class (ZF K ι)) (h : ℝ → ℂ)

/-- Local summand of the diagonal class. Uses midpoint normalization
(no factor `exp(−time/2)` in test; contacts in `reg` use the weighted
symmetric normalization). `x` is a chosen point over `v`.
-/
def placeTerm (v : Place F) (x : PlacePt K) : ℂ :=
  absDegree v.Comp *
    x.reg (extend (KF K ι) (fun z => h z.1.toAdd * E.dual.char z))

variable [FullLocal K]

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
/-- The contribution to the log conductor, including the discriminant part. -/
def finiteLog (v : FinPlace F) : ℂ :=
  (((E.toParam.comp (Prolong.std K ι v).locFin).artin : ℂ) +
    (absDiffExp v.Comp : ℂ) * E.toParam.dim) * v.logNorm

/-- P3 places:formula, places:sum (trace identification separate). -/
structure PlaceFormula : Prop where
  finite (v : FinPlace F) (x : PlacePt K) :
    x.place ι = v → placeTerm E h v x =
      (∑' m, E.euler.primeTerm h (v,m)) +
      conj (∑' m, E.euler.primeTerm (fun z => conj (h (-z))) (v,m)) -
      finiteLog E v * h 0
  arch (v : InfinitePlace F) (x : PlacePt K) :
    x.place ι = v → placeTerm E h v x =
      archHalf (E.euler.arch v) h +
      conj (archHalf (E.euler.arch v) (fun z => conj (h (-z))))
  sum (x : Place F → PlacePt K) : (∀ v, (x v).place ι = v) →
    HasSum (fun v => placeTerm E h v (x v)) (E.euler.trace h)

end

variable (K) [FullLocal K]

class PlaceLaw : Prop where
  formula {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : URep.Class (ZF K ι)) (h : ℝ → ℂ) :
    ContDiff ℝ ∞ h → HasCompactSupport h → PlaceFormula E h

end OAI.NumberTheory.Langlands.FundamentalCurve
