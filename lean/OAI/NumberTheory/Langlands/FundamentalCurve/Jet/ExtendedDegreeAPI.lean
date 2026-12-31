module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI

/-!
# Extended degree laws for jets

For firm profiles that admit firm LSC majorants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (l : t.Label G) (m : Sample P G)

section
variable (port : Port L) (w : ℝ) (f : Profile G) (C : R.Bundle) (Y : C.Cut)

local notation "S" => port.S t w
local notation "F" => port.F l w
local notation "J" g:arg => jet l m port w g C Y
local notation "D" g:arg => port.D l w g C
local notation "Rational" => Bundle.Rational (C.tensor (port.S t w))
local notation "d" => Bundle.d (C.tensor (port.S t w))
local notation "sat" => Bundle.sat (C.tensor (port.S t w))

structure ThickLaws' : Prop where
  rational : Rational (J f)
  degree : (d (J f)).toReal - (d (D f)).toReal =
    rk Y * (S).coDeg (F f) + t.mult * f.moment * (C.d Y).toReal
  restrict {a b} : a ≤ b → b ≤ f → (S).Rational (F a) → (S).Rational (F b) →
    sat (J b) ⊔ sat (D a) = sat (J a)

end

def Covered (f : Profile G) : Prop :=
  ∃ g : Profile G, f ≤ g ∧ Firm l g ∧ ∃ h : Profile G, dist g h = 0 ∧ LowerSemicontinuous h.toFun

structure ExtendedDegreeLaws : Prop extends DegreeLaws l m where
  extended {port : Port L} {w f C Y} :
    Covered l f → port.Broad w f → Firm l f → m.Code C Y → ThickLaws' l m port w f C Y

class ExtendedDegreeAPI : Prop extends DegreeAPI where
  extendedDegreeLaws : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → t.Full → ExtendedDegreeLaws l m

theorem Setup.extendedDegreeLaws [Ambient R] [T2Space G] [SecondCountableTopology G]
    [ExtendedDegreeAPI] {l : t.Label G} {m : Sample P G} (h : Setup l m) :
    t.Full → ExtendedDegreeLaws l m := ExtendedDegreeAPI.extendedDegreeLaws h

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
