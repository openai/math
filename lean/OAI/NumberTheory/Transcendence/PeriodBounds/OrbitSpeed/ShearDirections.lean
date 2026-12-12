module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MeasurementLaws

/-!
# The two directions

Companion to `Diamonds`, for either comparator.
The situation is the same: one pair being compared
against a diagonal pair on one of its entries.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

variable [Digit] {A : Arena} {t : Therm}
local notation "N" => ComplexState A t Unit

def Swaps (a b x y : N) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def Controlled (P : PairGauge) (a b : N) (B : ℝ) (u v : N) : Prop :=
  Edge u v ∧ P.X u v + P.Y u v ≤ 1000 * (P.H a b + B^2)

structure ShearDirectionBounds (P : PairGauge) : Prop where
  speed {x y c : N} (hx : x.Maxwell) (hy : y.Maxwell) (hc : c = x ∨ c = y)
      {B : ℝ} (hd : DilationSpeedBound c B) (m : Bool) :
    ShearBound (down m c c) (down m x y) (4 * B) ∧ ShearBound (up m x y) (up m c c) (4 * B)
  cost {x y : N} (h : Edge x y) {b : ℝ} (hs : ShearBound x y b ∨ ShearBound y x b) :
    P.X x y + P.Y x y ≤ 2 * P.H x y + 6 * b^2
  left {a b x y : N} (h : Edge a b) (order : Swaps a b x y) {B : ℝ}
      (hd : DilationSpeedBound a B) (m : Bool) :
    Controlled P a b B (down m a a) (down m x y) ∧ Controlled P a b B (up m a a) (up m x y)
  right {a b x y : N} (h : Edge a b) (order : Swaps a b x y) {B : ℝ}
      (hd : DilationSpeedBound b B) (m : Bool) :
    Controlled P a b B (down m x y) (down m b b) ∧ Controlled P a b B (up m x y) (up m b b)

class Lead : Prop where
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}
    (hP : Matches P) : ShearDirectionBounds (A := A) (t := t) P

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
