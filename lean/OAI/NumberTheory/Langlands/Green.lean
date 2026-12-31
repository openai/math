module

public import OAI.NumberTheory.Langlands.Moment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Prefix
public import OAI.NumberTheory.Langlands.Profile.OpenStep

/-!
# Local Green formula

Target Paper II `fc:O11:green`. The tape scope in that theorem is any full
tape with the same Artin motions up to sparse omissions (`Speaks`),
and profiles are compact steps with lsc representatives (`OpenStep`).
We generalize to regular lsc for most of the conclusions.

* Width is broad. In the disjointness hypothesis of `BraidOK`,
  pointwise disjointness and a.e. disjointness coincide (lsc).
* `A.interaction C` is the inner integral in the formula (order switched,
  Tonelli).
* Through duration `s` the phrase “factors through ... modulo evaluated length
  zero” means precisely `Lower` at `s` on the mark: the image of the kernel has
  zero evaluated length after reduction. Indeed reducing the epic evaluation
  preserves its cokernel presentation, as does quotient by length zero.
* “Upper depth” via `Done`: stabilization of evaluated cokernel at that
  duration, i.e. the longer-window image contains (modulo length zero)
  the prefix discarded towards that duration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory Profile
open scoped Ac ENNReal

namespace Base

variable (B : Base)

/-- Conclusions at one braid. -/
structure GreenFormula (F : GField) {L} {t : Tape B.P L} (l : t.Label F.G)
    (w : ℝ) (H A C : Profile F.G) : Prop where
  left : l.slots.GOK w H (H+A)
  right : l.slots.GOK w (H+C) (H+C+A)
  induced :
    l.slots.braid w H A C ≫ₐ l.slots.inc w H (H+A) =
      l.slots.inc w (H+C) (H+C+A) ≫ₐ l.slots.res w (H+C+A) (H+A)
  monic : (l.slots.braid w H A C).Monic
  torsion : IsTorsion (l.slots.braid w H A C).range.quot
  finite i (e : (B.compact i).Eval) : e.loss (l.slots.braid w H A C).range.quot < ∞
  loss i (e : (B.compact i).Eval) :
    e.loss (l.slots.braid w H A C).range.quot =
      ENNReal.ofReal t.mult *
        ∫⁻ z, ENNReal.ofReal (A.interaction C z) ∂B.kernelMeasure F i e
  loss' i (e : (B.compact i).Eval) :
    e.loss (l.slots.braid w H A C).range.quot =
      ENNReal.ofReal t.mult *
        ∫⁻ a, ENNReal.ofReal (A a * TimeGroup.scale a) *
          (∫⁻ z, ENNReal.ofReal (C (a*z)) ∂B.kernelMeasure F i e)
        ∂TimeGroup.kappa F.G
  exhausts :
    let M := (l.slots.braid w H A C).range.quot
    (∑' i, ∫⁻ e, e.loss M ∂(B.compact i).law) = ENNReal.ofReal (B.R.deg M)
  upper i (e : (B.compact i).Eval)
      (h : i = none → Disjoint (tsupport A) (tsupport C)) :
    Integrable (roof (Profile.upper A C)) (B.kernelMeasure F i e) ∧
    e.Done (l.slots.braid w H A C).range.quot
      (∫ z, roof (Profile.upper A C) z ∂B.kernelMeasure F i e)
  necessity (h : H = 0) (ha : A.OpenStep) (hc : C.OpenStep) (e : B.infinity.Eval) {s} :
    e.Done (l.slots.braid w H A C).range.quot s →
    Disjoint (tsupport A) (tsupport C)

/-- Full theorem for any primal phase with Artin motion off sparse primes. -/
structure GreenLaw (F : GField) {L} {t : Tape B.P L} (l : t.Label F.G) : Prop where
  slots : l.HasSlots
  step {A} : OpenStep A → l.RegularLsc A
  sigmaFinite i (e : (B.compact i).Eval) : SigmaFinite (B.kernelMeasure F i e)
  slot_ok {A w} : l.RegularLsc A → A.mass < w → l.slots.OK w A
  rational {A w} : l.RegularLsc A → A.mass < w → (t.T w).Rational (l.kernel w A)
  erosion_integrable i (e : (B.compact i).Eval) (U : Profile F.G) :
    1 ∉ tsupport U → Integrable U (B.kernelMeasure F i e)
  braid {w H A C} : l.BraidOK w H A C → B.GreenFormula F l w H A C
  erosion i (e : (B.compact i).Eval) {w : ℝ} {A C U : Profile F.G} :
    l.RegularLsc A → l.RegularLsc C → A.mass < w →
    1 ∉ tsupport U →
    C.Covers (grow A.shadow U.shadow) →
    e.Lower (l.mark w A C) (∫ z, U z ∂B.kernelMeasure F i e)
  /-- Explicit window version, “factors through” in the sense that the image
  of the window kernel has evaluated length zero (with window evaluations epic
  by the slot laws). -/
  window i (e : (B.compact i).Eval) {w : ℝ} {A C U : Profile F.G} :
    l.RegularLsc A → l.RegularLsc C → A.mass < w → C.mass < w →
    1 ∉ tsupport U →
    C.Covers (grow A.shadow U.shadow) →
    ∀ r s, s - r ≤ (∫ z, U z ∂B.kernelMeasure F i e) →
    let R := (B.compact i).reduce r s
    e.len ((R.map (l.eval w A)).push (R.map (l.eval w C)).ker).obj = 0

end Base

class FundamentalCurve.GreenTheory : Prop where
  /-- Part of the result is nonvacuity at every level. -/
  exists_artin_tape (B : Base) [B.Valid] (F : GField) :
    ∃ L, ∃ t : Tape B.P L, ∃ l : t.Label F.G, l.Speaks (B.artin F)
  greenLaw (B : Base) [B.Valid] (F : GField) {L} {t : Tape B.P L} {l : t.Label F.G} :
    l.Speaks (B.artin F) → B.GreenLaw F l

namespace Base
export FundamentalCurve.GreenTheory (greenLaw)
end Base
end OAI.NumberTheory.Langlands
