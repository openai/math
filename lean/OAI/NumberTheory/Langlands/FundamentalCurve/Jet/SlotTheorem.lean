module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Basic
public import OAI.NumberTheory.Langlands.RankedGrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd


/-!
# Jets on slots

Paper 2 `fc:M:jets`. The cuts used as coefficients are horizontal cuts of a neutral
wire (here: core, including neutrality). Rational ones among these are called codes.
Rank, degree, distance actual—not divided by tape multiplier. Grades are represented
**inside the ambient wire**, as in `grCut`. Subtract ranks/degrees of denominator.
Include all actual profile representatives (pointwise meshes via right-uniform
neighborhoods; null changes do not matter; boxes use half-open bands).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}


namespace Slot

variable (l)
variable (B : Box L) (w : ℝ) (C : R.Bundle)

local notation:max "S" => t.S B w
local notation:max "F" => l.slotK B w
local notation:max "V" => C.tensor (t.S B w)

/-- Profile filtration in product with the coefficient bundle. -/
abbrev den (a : Profile G) : (V).Cut :=
  (tLeft C.gen).sub (F a)

local notation:max "D" => den l B w C

/-- Grading, lifted. -/
abbrev gr (a b : Profile G) (X : (V).Cut) :=
  grCut (D b) (D a) X

variable (m) (Y : C.Cut)
local notation:max "J" => slotJet l m B w C Y
local notation:max "grd" => gr l B w C

/-- Conclusions for a single horizontal coefficient and grade. -/
structure Grade (a b : Profile G) : Prop where
  antitone : F b ≤ F a
  den_anti : D b ≤ D a
  size : rk (F a) - rk (F b) = t.mult * (b-a).mass
  rank : rk (grd a b J) - rk (D b) = t.mult * (b-a).mass * rk Y
  sp {v : R.Place} (s : Specialization v) [s.Good] (x y) :
    s.sp x y V (grd a b J) =
      grCut (s.sp x y V (D b)) (s.sp x y V (D a)) (s.sp x y V J)

/-- Further conclusions at rational endpoints and for a code. -/
structure GradedRational (a b : Profile G) : Prop where
  rational : (V).Rational (grd a b J)
  degree : (V).rd (grd a b J) - (V).rd (D b) =
    rk Y * ((S).rd (F a) - (S).rd (F b)) + t.mult * (b-a).moment * C.rd Y
  sat : (V).sat (grd a b J) =
    grCut ((V).sat (D b)) ((V).sat (D a)) ((V).sat J)
  den (f) : (S).Rational (F f) → (V).Rational (D f)

variable {B w C Y}

end Slot

variable (l m)
local notation:max "J" => slotJet l m
local notation:max "grd" => Slot.gr l

/-- Generic PP operations on a slot, neutral coefficients: sends maps,
pullbacks, clear cuts, cylinders (left spectator). Adding meet and join,
this includes all PP operations as composites. -/
structure SlotNatural (B : Box L) (w : ℝ) : Prop where
  inf {C Y Z} : m.Core C Y → m.Core C Z →
    J B w C (Y ⊓ Z) = J B w C Y ⊓ J B w C Z
  sup {C Y Z} : m.Core C Y → m.Core C Z →
    J B w C (Y ⊔ Z) = J B w C Y ⊔ J B w C Z
  push {A C : R.Bundle} {X} {u : Mor A.gen C.gen} : m.Core A X → C.Neutral → A.Integral C u →
    J B w C (u.push X) = (u ▷ₐ (t.S B w).gen).push (J B w A X)
  pull {A C : R.Bundle} {Y} {u : Mor A.gen C.gen} : m.Core C Y → A.Neutral → A.Integral C u →
    J B w A (u.pull Y) = (u ▷ₐ (t.S B w).gen).pull (J B w C Y)
  clear {C : R.Bundle} {Y} : C.Neutral → C.Clear Y →
    J B w C Y = (tRight (t.S B w).gen).sub Y
  spectator {A C : R.Bundle} {Y} : m.Core C Y → A.Neutral →
    J B w (A.tensor C) ((tLeft A.gen).sub Y) =
      (tAssoc A.gen C.gen (t.S B w).gen).hom.pull ((tLeft A.gen).sub (J B w C Y))

/-- Under a phase (`l`), with its return sample (`m`). Results on single slots
as well as changes of slot. -/
structure SlotTheorem : Prop where
  bottom (B w) : l.slotK B w B.profile = ⊥
  top (B w) : l.slotK B w 0 = ⊤
  rank {C Y} : m.Core C Y → ∀ B w,
    rk (J B w C Y) = rk Y * (t.S B w).rank
  rational {C Y} : m.Code C Y → ∀ B w, (C.tensor (t.S B w)).Rational (J B w C Y)
  grade {C Y} : m.Core C Y → ∀ (B : Box L) w {a b}, a ≤ b → b ≤ B.profile →
    Slot.Grade l m B w C Y a b
  graded {C Y} : m.Code C Y → ∀ (B : Box L) w {a b}, a ≤ b → b ≤ B.profile →
    (t.S B w).Rational (l.slotK B w a) → (t.S B w).Rational (l.slotK B w b) →
    Slot.GradedRational l m B w C Y a b
  thin {C Y} : m.Core C Y → ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧
      ∀ (B : Box L) w {a b : Profile G} z, a ≤ b → b ≤ B.profile → (b-a).Thin U c z →
        dist (grd B w C a b (J B w C Y))
          (grd B w C a b ((tRight (t.S B w).gen).sub (m.act C z Y))) ≤
            t.mult * (b-a).mass * ε
  natural : ∀ B w, SlotNatural l m B w
  restrict {C Y} : m.Core C Y → ∀ {A B}, A ≤ B → ∀ w,
    (C.gen ◁ₐ t.resG B A w).push (J B w C Y) = J A w C Y
  -- Hence generic splitting on complementary subbands (binary direct sum criterion
  -- below plus rank formula above identifies the subdirect product as the product).
  splits {A A' B : Box L} : A ≤ B → A' ≤ B →
    A.profile ⊔ A'.profile = B.profile (G := G) →
    A.profile ⊓ A'.profile = (0 : Profile G) → ∀ w,
      (t.resG B A w).ker ⊓ (t.resG B A' w).ker = ⊥ ∧
        (t.S A w).rank + (t.S A' w).rank = (t.S B w).rank
  restrict_sat {C Y} : m.Code C Y → ∀ {A B}, A ≤ B → ∀ w,
    (C.obj ◁ₐ t.res B A w).push ((C.tensor (t.S B w)).sat (J B w C Y)) =
      (C.tensor (t.S A w)).sat (J A w C Y)
  radix {C Y} : m.Core C Y → ∀ {p u w}, p ∈ t.uses → u ≤ w → ∀ B,
    (t.radSG p B u w).IsIso ∧
      (C.gen ◁ₐ t.radSG p B u w).push (J B u C Y) = J B w C Y
  cross {C Y} : m.Core C Y → ∀ {p j A B x y}, p ∈ t.uses → Cross p j A B x y → ∀ w,
    (C.obj ◁ₐ t.cross p A B w x y).push
      ((P.spec p).spTensor x y C (t.S A w) (J A w C Y)) =
      (P.spec p).spTensor x y C (t.S B w) (J B w C Y)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
