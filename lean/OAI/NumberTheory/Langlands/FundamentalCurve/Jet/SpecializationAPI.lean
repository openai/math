module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpTensor

/-!
# Specialization laws for jets

Use for Paper 2 `fc:M:jets` (specialization, crossing), O8 and later applications.
Restrictions and grading even at fitting widths and for nonregular packets.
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

variable {v : R.Place} (s : Specialization v)

local notation "J" g:arg => jet l m port w g C Y
local notation "D" g:arg => port.D l w g C
local notation "sp" x:arg y:arg X:arg => s.sp x y (C.tensor (port.S t w)) X

structure PlaceLaws : Prop where
  eval {k} : m.Code C Y → SlopeLower C Y k → 0 ≤ w → f.mass ≤ w + k → ∀ x y,
    ((v.reduce x y).map (C.obj ◁ₐ port.ev t w)).push
      (s.sp x y (C.tensor (t.T w)) ((jetSource l).sections m w C Y)) ⊔ sp x y (D f) =
      sp x y (J f)
  restrict {a} : a ≤ f → ∀ x y, sp x y (J f) ⊔ sp x y (D a) = sp x y (J a)
  grade {a b} : a ≤ b → b ≤ f → ∀ x y,
    grCut (sp x y (D b)) (sp x y (D a)) (sp x y (J f)) =
      sp x y (layer l m port w a b C Y)
  res {port' : Port L} : port' ≤ port → port'.Fits w f →
    WindowIso s (C.tensor (port.S t w)) (C.tensor (port'.S t w))
      (C.obj ◁ₐ port.res port' t w) (J f) (jet l m port' w f C Y)
  rad {w' p} : w ≤ w' → p ∈ t.uses → v.Coprime (P.place p) →
    WindowIso s (C.tensor (port.S t w)) (C.tensor (port.S t w'))
      (C.obj ◁ₐ port.rad t p w w') (J f) (jet l m port w' f C Y)

end

structure SpecializationLaws : Prop extends DegreeLaws l m where
  places {port : Port L} {w f C Y} :
    port.Fits w f → m.Core C Y →
    ∀ {v : R.Place} (s : Specialization v) [s.Good], PlaceLaws l m port w f C Y s
  slot_cross {p j A B} (w) {x y C Y} :
    p ∈ t.uses → Cross p j A B x y → m.Core C Y →
    (C.obj ◁ₐ t.cross p A B w x y).push
        ((P.spec p).spTensor x y C (t.S A w) (slotJet l m A w C Y)) =
      (P.spec p).spTensor x y C (t.S B w) (slotJet l m B w C Y)

class SpecializationAPI : Prop extends DegreeAPI where
  specializationLaws : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → t.Full → SpecializationLaws l m

theorem Setup.specializationLaws [Ambient R] [T2Space G] [SecondCountableTopology G]
    [SpecializationAPI] {l : t.Label G} {m : Sample P G} (h : Setup l m) :
    t.Full → SpecializationLaws l m := SpecializationAPI.specializationLaws h

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
