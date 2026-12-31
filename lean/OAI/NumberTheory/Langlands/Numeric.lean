module

public import OAI.NumberTheory.Langlands.Fare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Numerical interface to the peak argument

Corresponds to results in P4 peaks §peak:evaluation, rees §rees:bounds;
designed for P5 vert:prices. A score is for a fixed mask, center measurement
pair, and input. Use *normalized* fares and readings in evaluating against it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Lab.Fare

/-- Phase comparisons of fares via ranks. -/
def Ge (f : Fare) (p : ℝ) : Prop := ∀ q, q + 1 < p → f.r q = 0
def Low (f : Fare) (p : ℝ) : Prop := ∀ q, p < q → f.r q = 0

variable {C : TriCat.{0}} (P : Price C) (X : C) (p : ℝ)

@[simp] theorem _root_.OAI.NumberTheory.Langlands.Price.fare_ge : (P.fare X).Ge p ↔ P.Ge p X := P.ge_iff_r.symm
@[simp] theorem _root_.OAI.NumberTheory.Langlands.Price.fare_low : (P.fare X).Low p ↔ P.Low p X := P.low_iff_r.symm

theorem smul_ge (f : Fare) {t : ℝ} (h : 0 < t) :
    (t • f).Ge p ↔ f.Ge p := by simp [Ge, show (t • f).r = fun q => t * f.r q from rfl, h.ne']

theorem smul_low (f : Fare) {t : ℝ} (h : 0 < t) :
    (t • f).Low p ↔ f.Low p := by simp [Low, show (t • f).r = fun q => t * f.r q from rfl, h.ne']

end Lab.Fare

namespace Peak
open Lab

abbrev Bivar := MvPolynomial Bool ℂ
def ev (p : Bivar) (x y : ℂ) : ℂ := p.eval (fun i => if i then y else x)

/-- Constants. C already includes both slots. d is the normal dimension. -/
structure Key where
  d : ℕ
  D : ℕ
  C : ℝ
  γ : ℝ
  bound : ℝ → ℝ

structure Key.OK (K : Key) : Prop where
  d_pos : 0 < K.d
  le : K.d ≤ K.D
  C_pos : 0 < K.C
  pos : 0 < K.γ
  le_one : K.γ ≤ 1
  one_le (r) : 1 ≤ K.bound r

/-- Parameter at which to evaluate the source. -/
def Key.source (K : Key) (a b : ℝ) (z : ℂ) : ℂ := z - b + ↑(K.C * a)

@[simp] theorem Key.im_source (K : Key) (a b : ℝ) (z : ℂ) :
    (K.source a b z).im = z.im := by simp [source]

/-- Euler polynomial, X-center measurement polynomial, Y-center measurement
polynomial. Variables: (aperture, total nominal width). -/
structure Score where
  Z : Bivar
  X : Bivar
  Y : Bivar

/-- Degree bounds and peak:balance with allowed discrepancy η.
`inp` is the fare of the input as a function of price. -/
structure Score.OK (s : Score) (K : Key) (inp : ℂ → Fare) (η : ℝ) : Prop where
  deg_Z : s.Z.totalDegree ≤ K.D
  deg_X : s.X.totalDegree ≤ K.D
  deg_Y : s.Y.totalDegree ≤ K.D
  balance (a b : ℚ) : 0 < a → a ≤ 1 →
    ‖ev s.X a b - ev s.Y a b‖ ≤
      η * (1 + K.bound 1 * (a:ℝ)^K.γ) * (inp (K.source a b Complex.I)).m

/-- Fare comparison for one evaluation at aperture a, static width b,
price z (= sum of prices in joint case). -/
structure Score.Rates (s : Score) (K : Key) (inp : ℂ → Fare) (a b : ℝ) (z : ℂ)
    (out : Fare) : Prop where
  Z : out.Z = ev s.Z a (b - z)
  charge (r) : a / z.im ≤ r →
    ‖out.Z - (inp (K.source a b z)).Z‖ ≤ K.bound r * (a / z.im) * (inp (K.source a b z)).m
  ge (p) : (inp (K.source a b z)).Ge p → out.Ge p
  low (r) : a / z.im ≤ r → ∀ p, (inp (K.source a b z)).Low p →
    out.Low (p + K.bound r * (a / z.im)^K.γ)
  mass (r) : a / z.im ≤ r →
    out.m ≤ (1 + K.bound r * (a / z.im)^K.γ) * (inp (K.source a b z)).m

end Peak
end OAI.NumberTheory.Langlands.LatticeModifications
