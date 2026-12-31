module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
public import OAI.NumberTheory.Langlands.PortAPI

/-!
# Degree laws for jets

Assuming fullness. Code coefficients. The `Thick` packet may be e.g. a whole slot;
degree and saturation on rational grades within such a packet.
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

structure ThickLaws : Prop where
  rational : Rational (J f)
  degree : (d (J f)).toReal - (d (D f)).toReal =
    rk Y * (S).coDeg (F f) + t.mult * f.moment * (C.d Y).toReal
  eval {k} : SlopeLower C Y k → 0 ≤ w → f.mass < w + k →
    (C.obj ◁ₐ port.ev t w).push
      ((C.tensor (t.T w)).sat ((jetSource l).sections m w C Y)) ⊔ sat (D f) =
      sat (J f)
  rational_sub {a} : a ≤ f → (S).Rational (F a) → Rational (J a)
  rational_layer {a b} : a ≤ b → b ≤ f → (S).Rational (F a) → (S).Rational (F b) →
    Rational (layer l m port w a b C Y)
  degree_layer {a b} : a ≤ b → b ≤ f → (S).Rational (F a) → (S).Rational (F b) →
    (d (layer l m port w a b C Y)).toReal - (d (D b)).toReal =
      rk Y * (((S).d (F a)).toReal - ((S).d (F b)).toReal) +
      t.mult * (b - a).moment * (C.d Y).toReal
  restrict {a b} : a ≤ b → b ≤ f → (S).Rational (F a) → (S).Rational (F b) →
    sat (J b) ⊔ sat (D a) = sat (J a)
  res {port' : Port L} : port' ≤ port → port'.Thick l w f →
    (C.obj ◁ₐ port.res port' t w).push (sat (J f)) ⊔
        (C.tensor (port'.S t w)).sat (port'.D l w f C) =
      (C.tensor (port'.S t w)).sat (jet l m port' w f C Y)

end

structure DegreeLaws : Prop extends GenericLaws l m where
  slots : SlotLaws l
  thick {port : Port L} {w f C Y} :
    port.Thick l w f → m.Code C Y → ThickLaws l m port w f C Y
  slot_res {A B : Box L} (w) {C Y} : B ≤ A → m.Code C Y →
    (C.obj ◁ₐ t.res A B w).push ((C.tensor (t.S A w)).sat (slotJet l m A w C Y)) =
      (C.tensor (t.S B w)).sat (slotJet l m B w C Y)

class DegreeAPI : Prop extends GenericAPI, SlotAPI where
  degreeLaws : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → t.Full → DegreeLaws l m

theorem Setup.degreeLaws [Ambient R] [T2Space G] [SecondCountableTopology G]
    [DegreeAPI] {l : t.Label G} {m : Sample P G} (h : Setup l m) :
    t.Full → DegreeLaws l m := DegreeAPI.degreeLaws h

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
