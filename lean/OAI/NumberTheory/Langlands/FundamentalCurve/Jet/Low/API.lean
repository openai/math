module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.Profile.Edge
public import OAI.NumberTheory.Langlands.CompactBasic


/-!
# Filtered upper bound for mixed-slot estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (l : t.Label G) (i : Box L) (f : Profile G) (v : ℝ) (C : R.Bundle)

local notation:max "S" => l.slots.slot v f
local notation:max "D" => AF.sub (tLeft C.gen)
local notation:max "T" => C.tensor (l.slots.slot v f)

/-- Kernel flag on slot, using any containing box. -/
def flag (a : Profile G) : (S).Cut :=
  ((t.S i v).map S (l.boxMap i v f)).push (l.slotK i v a)

def Steps (a : Profile G) : Prop := l.Regular a ∧ a ≤ f

local notation:max "F" => flag l i f v

abbrev grade (X : (T).Cut) (a b : Profile G) : (T).Cut :=
  grCut (D (F b)) (D (F a)) X

abbrev cyl (Y : C.Cut) (a b : Profile G) : (T).Cut :=
  cylGrade C S (F b) (F a) Y

/-- On thin profile steps near any label, grades are sandwiched between
the cylinders of two cuts. -/
def Sandwich (X : (T).Cut) (Y Z : TimeGroup G → C.Cut) : Prop :=
  ∀ z ∈ tsupport f, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in Profile.edge (Steps l f) z,
      let G' := grade l i f v C X j.1 j.2
      gap (cyl l i f v C (Y z) j.1 j.2) G' + gap G' (cyl l i f v C (Z z) j.1 j.2) ≤
        t.mult * (j.2 - j.1).mass * ε

def bill (h : ℝ) (g : TimeGroup G → ℝ) : ℝ :=
  t.mult * (∫ z, g z * f z ∂(kappa G)) + h * (S).deg

/-- Rank bound and balanced case. -/
def Exact : Prop :=
  ∀ {X Y Z h}, Sandwich l i f v C X Y Z →
  0 ≤ h → (∀ z ∈ tsupport f, rk (Z z) ≤ h) →
  rk X ≤ h * (S).rank ∧
    (rk X = h * (S).rank → ∀ g : TimeGroup G → ℝ, ContinuousOn g (tsupport f) →
      (∀ z ∈ tsupport f, C.d (Z z) ≤ ↑(g z)) →
      (T).d X ≤ ↑(bill l f v h g))

/-- Bound admitting a rank deficit. The constant does not depend on v
or any of the coefficient data. -/
def Estimate (w k : ℝ) : Prop :=
  ∀ {X Y Z h}, Sandwich l i f v C X Y Z →
  0 ≤ h →
  (∀ z ∈ tsupport f, rk (Z z) ≤ h ∧ Y z ≤ Z z ∧ C.Rational (Y z) ∧ C.Rational (Z z)) →
  ∀ g : TimeGroup G → ℝ, ContinuousOn g (tsupport f) →
  ∀ n : ℝ,
  (∀ z ∈ tsupport f, ∀ W, Y z ≤ W → W ≤ Z z →
    C.d W ≤ ((g z + (n + (v-w) * scale z) * (h - rk W) : ℝ) : EReal)) →
  (T).d X ≤ ((bill l f v h g + (n+k) * (h * (S).rank - rk X) : ℝ) : EReal)

class MixAPI : Prop where
  balanced : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → l.HasSlots →
    ∀ {f}, l.SlotOK 0 f → ∀ {i : Box L}, f ≤ i.profile → ∀ v C, Exact l i f v C
  estimate : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {l : t.Label G} {m : PrimeMotion P G},
    l.Phase m → t.Full → t.mult = 1 →
    ∀ {f}, l.SlotOK 0 f → ∀ {i : Box L}, f ≤ i.profile →
      ∀ w, ∃ k, ∀ v C, Estimate l i f v C w k

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
