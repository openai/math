module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Signed
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.PhaseCost

/-!
# Extremal signed phase tests

`extremalLow` approximately minimizes the maximum of the phase cost and
the excess length. The state `spark` adds an integer band at higher digits.
`DigitPhase.Facts` gives uniform bounds for elliptic comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

open DigitPhase

namespace MatrixAction

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)

/-- Score for low-cost activation. -/
def tariff (s : Bool) {lo : ℕ} (x : A (Line lo)) : ℝ :=
  max (T.pay x (color s)) (A.length x - Real.log k)

/-- Any near-minimizer (existence and bounds in the proof). -/
def extremalLow (s : Bool) (lo : ℕ) : A (Line lo) := by
  classical
  exact if h : ∃ x : A (Line lo), Caps 0 1 x ∧ ∀ y : A (Line lo), Caps 0 1 y →
      T.tariff s x ≤ T.tariff s y + 1 then h.choose else A.anchor _ 0

def spark (s : Bool) (lo hi : ℕ) {n : ℕ} (h : n = lo + hi) : A (Line n) :=
  run (Line.chart lo hi h).symm (T.extremalLow s lo ⊠ A.anchor _ 1)

end MatrixAction

namespace DigitPhase

/-- Phase query in elliptic coordinates. -/
def tone {n : ℕ} (lo : ℕ) (τ : ℂ) (y : Line n) : ℂ :=
  ((Line.cut 0 lo y).1.frac : ℂ) + τ * ((Line.cut 0 lo y).2.frac : ℂ)

theorem tone_twist {n : ℕ} (lo : ℕ) (s : Bool) (y : Line n) :
    tone lo (twist s Complex.I) y = color s (Line.cut 0 lo y) :=
  (color_eq ..).symm

def step (A : StateSpace) (lo hi : ℕ) {n : ℕ} (h : n = lo + hi) : A (Line n) :=
  run (Line.chart lo hi h).symm (A.anchor _ 0 ⊠ A.anchor _ 1)

structure ExtremalBounds {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀) (s : Bool)
    (lo hi : ℕ) {n : ℕ} (h : n = lo + hi) (B : ℝ) (x : A (Line n)) : Prop where
  lower : Lower 0 x
  pay : T.pay x (tone lo (twist s Complex.I)) ≤ B
  dist_sq : dist x (step A lo hi h) ^ 2 ≤ Real.log k + B

/-- Assembly node. -/
class Facts : Prop where
  spark_ok (C₀ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {A k} (T : MatrixAction A k C₀) s lo hi {n} (h : n = lo + hi),
      ExtremalBounds T s lo hi h B (T.spark s lo hi h)
  dist_step_gain {A k C₀} (T : MatrixAction A k C₀) (lo hi : ℕ) {n} (h : n = lo + hi)
      (hk : k ≤ 2^lo) {τ : ℂ} (hτ : ‖τ‖ ≤ 4)
      {x : A (Line n)} (hx : Lower 0 x) :
    √(Real.log k) ≤ dist x (step A lo hi h) + 64 * (1 + T.pay x (tone lo τ))
  pair_gain {A k C₀} (T : MatrixAction A k C₀) (lo hi : ℕ) {n} (h : n = lo + hi)
      (hk : k ≤ 2^lo) {τ τ' : ℂ} (hτ : ‖τ‖ ≤ 4) (hτ' : ‖τ'‖ ≤ 4)
      {x : A (Line n × Line n)} (hx : Lower 0 x) :
    √(2 * Real.log k) ≤ dist x (step A lo hi h ⊠ step A lo hi h) +
      128 * (1 + T.pay x (fun y => tone lo τ y.1) + T.pay x (fun y => tone lo τ' y.2))

end DigitPhase
end OAI.NumberTheory.Transcendence.Schanuel
