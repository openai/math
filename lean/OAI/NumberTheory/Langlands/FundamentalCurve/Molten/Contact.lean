module

public import Mathlib.MeasureTheory.Measure.Support
public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Cosets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalOverlap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Red
public import OAI.NumberTheory.Langlands.Profile.Interaction

/-!
# Contact package at a pitch

Paper 2 `fc:M:contact`. Primal translation. We use **raw** lengths (i.e.,
the contact formula carries an extra multiplier), and the wave slice itself
rather than normalizing to a probability.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Arith _root_.MeasureTheory

variable {L : ℝ}

/-- Parameters for a pair of contact slots `A B` in a larger thickness `C`. -/
structure Range (p : Nat.Primes) (j : ℤ) (A B C : Box L) (w d : ℝ) : Prop where
  forward : 0 < j
  band : C.band = A.band
  thick : A.age + B.age ≤ C.age
  long : (A.age + B.age) * logPrime p * A.band.upper ≤ d
  cross : Cross p j C B (-d) 0
  broad : C.age * logPrime p < w

variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (l : t.Label G) {p : Nat.Primes} (e : P.Eval p)

/-- Raw contact computed on the tape, on the window of duration `d`. -/
def contact (w d : ℝ) (f g : Profile G) : ℝ :=
  e.tapeOverlap (P.spec p) l w d f g

/-- Equivalent calculation in the larger thickness. In dual terms this is intersection
of annihilators pushed into its dual window. -/
def slotContact (A B C : Box L) (w a b : ℝ) (f g : Profile G) : ℝ :=
  e.gap ⊤
    ((t.resR p C A w a b).pull (l.spSlotK p A w a b f) ⊔
     (t.cross p C B w a b).pull (l.spSlotK p B w a b g))

def mixed (w d : ℝ) (f f' g g' : Profile G) : ℝ :=
  (contact l e w d f' g' - contact l e w d f g') -
  (contact l e w d f' g - contact l e w d f g)

structure Mixed (D : Set (TimeGroup G)) (j : ℤ) (A B : Box L) (w d : ℝ) : Prop where
  increments {f f' g g'} : f ≤ f' → f' ≤ A.profile → g ≤ g' → g' ≤ B.profile →
    0 ≤ mixed l e w d f f' g g' ∧
    (0 < mixed l e w d f f' g g' →
      ∃ h ∈ slice D p j, ∃ z ∈ tsupport ((f'-f : Profile G).toFun),
        z * (Multiplicative.ofAdd (j * logPrime p), h) ∈ tsupport ((g'-g : Profile G).toFun))

/-- Symmetric form of profile interaction for integration against the wave itself. -/
def pairing (f g : Profile G) (z : TimeGroup G) : ℝ :=
  Real.exp (z.1.toAdd / 2) * f.interaction g z

variable (p)

/-- Expected value and full-profile equality. -/
structure Expected (μ : Measure (TimeGroup G)) (A B : Box L) (w d : ℝ) : Prop where
  integrable {f g : Profile G} : f ≤ A.profile → g ≤ B.profile →
    Integrable (fun e => contact l e w d f g) (P.law p) ∧ Integrable (pairing f g) μ
  mean {f g : Profile G} : f ≤ A.profile → g ≤ B.profile →
    (∫ e, contact l e w d f g ∂P.law p) = t.mult * ∫ z, pairing f g z ∂μ
  full (e : P.Eval p) :
    contact l e w d A.profile B.profile = t.mult * ∫ z, pairing A.profile B.profile z ∂μ

def stamp {G : Type} (x : ℝ) : Set (TimeGroup G) :=
  {z | z.1.toAdd = x}

/-- Support on the group coordinate alone. -/
def onSupport (μ : Measure (TimeGroup G)) (x : ℝ) : Set G :=
  {g | (Multiplicative.ofAdd x,g) ∈ μ.support}

/-- Claims of `fc:M:contact`. `D` is the tangent stabilizer and `Ω` is the wave
measure. -/
structure Contact (D : P.Eval p → Set (TimeGroup G)) (Ω : Measure (TimeGroup G)) :
    Prop where
  slots {j A B C w d} : Range p j A B C w d →
    ∀ (e : P.Eval p) {f g}, f ≤ A.profile → g ≤ B.profile →
      ∀ a b, b - a = d →
        slotContact l e A B C w a b f g = contact l e w d f g
  /-- Eventual constancy; so contact is independent of allowed parameters. -/
  stable {j} {A B C : Box L} {w d} : Range p j A B C w d →
    ∀ (e : P.Eval p) {f g}, f ≤ A.profile → g ≤ B.profile →
      ∀ d', d ≤ d' → ∀ᶠ w' in Filter.atTop, contact l e w' d' f g = contact l e w d f g
  increments {j A B C w d} : Range p j A B C w d →
    ∀ (e : P.Eval p), Mixed l e (D e) j A B w d
  mass (j : ℤ) : 0 < j →
    Ω (stamp (j * logPrime p)) = ENNReal.ofReal
      (logPrime p * Real.exp (-(j * logPrime p) / 2))
  expected {j A B C w d} : Range p j A B C w d →
    Expected l p (Ω.restrict (stamp (j * logPrime p))) A B w d
  support (j : ℤ) : 0 < j →
    onSupport (Ω.restrict (stamp (j * logPrime p))) (j * logPrime p) =
      closure (⋃ e, slice (D e) p j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
