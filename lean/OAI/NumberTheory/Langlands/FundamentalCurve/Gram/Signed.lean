module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Signed moment API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]

/-- `(11,22,12)` coordinates of a symmetric pair. -/
abbrev Triple := Fin 3 → ℝ

def form (β : ℝ) (g : Triple) : ℝ :=
  g 0 * g 1 - β * (g 2)^2

def bracket (β : ℝ) (g T : Triple) : ℝ :=
  g 0 * T 0 + g 1 * T 1 + 2 * β * g 2 * T 2

/-- Centering & cross moments of the two symmetric scores (Paper 2 array lemma, (2)).
Use `a * word length` for `a` on a word. -/
structure Calibrated (a : ℝ) (μ : Measure Ω) (g T : Ω → Triple) : Prop where
  meas_g : Measurable g
  meas_T : Measurable T
  second_g (i) : MemLp (fun w => g w i) 2 μ
  finite_T : (range T).Finite
  mean_g (i) : ∫ w, g w i ∂μ = 0
  mean_T (i) : ∫ w, T w i ∂μ = 0
  det : ∫ w, form 1 (T w) ∂μ = 0
  covar (i j : Fin 3) : ∫ w, g w i * T w j ∂μ =
    if i ≠ j then 0 else if i = 2 then a/2 else a

/-- The signed moment comparison (`fc:alignment:moment`).
Use `a * word length` for `a` on a word; μ a probability measure. -/
structure Signed (a β : ℝ) (μ : Measure Ω) (g T : Ω → Triple) (v : Ω → ℝ) : Prop where
  second : MemLp v 2 μ
  mean : ∫ w, v w ∂μ = a
  le : ∫ w, (v w)^2 ∂μ ≤
    ∫ w, v w * bracket β (g w) (T w) - form 1 (T w) * form β (g w) ∂μ

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
