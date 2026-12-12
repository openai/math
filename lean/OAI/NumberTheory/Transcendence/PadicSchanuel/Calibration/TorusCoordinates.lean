module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.DeriveFintype
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-!
# Torus coordinates and specialization corners

Two coordinates take the values 1 or 2 to select successive sets of
monomials. The archimedean corner points carry chosen logarithms
normalized by the Tate period.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

/-- Coordinates are ordered here just for specifying definitions. -/
inductive ThetaLimit (n : ℕ)
  /-- y,v coordinates (the y indexed by inl). -/
  | x : Fin n ⊕ Fin n → ThetaLimit n
  /-- ArithmeticArcs. -/
  | t
  /-- LogScale. -/
  | u
  /-- Binary digit. -/
  | b
  /-- Short factorial helper. -/
  | j
  /-- Denominator shaper. -/
  | c
  /-- First shutter: 2 → 1 for prefix. -/
  | v
  /-- Second shutter: 2 → 1 to launch extras. -/
  | w
  deriving DecidableEq, Fintype

namespace Calibration

open PolyAction

variable {n : ℕ}

/-- Exponent budget per unit ramp. Prefix arguments are small and C-free.
When arc-comparing, one may use more shapes. -/
def band (extra : Bool) (k a : ℝ) : ThetaLimit n → ℝ := fun q =>
  if q = .c then
    if extra then k ^ (a / 8) else 0
  else
    if q = .j ∨ extra = false then k ^ (20 * a)
    else k ^ (1 - a / 3)

def Fits (extra : Bool) (k a : ℝ) (m : ThetaLimit n →₀ ℕ) : Prop :=
  ∀ q, (m q : ℝ) ≤ band extra k a q * m .u

/-- Allowed shapes for arguments moving the selected shutter. -/
structure ExpOK (extra : Bool) (k a : ℝ) (m : ThetaLimit n →₀ ℕ) : Prop where
  fits : Fits extra k a m
  pos : 0 < m .u
  active : 0 < m (if extra then .w else .v)
  independent : m (if extra then .v else .w) = 0

/-- The common and arc centers, selected by `false` and `true`, respectively. -/
structure TorusCenters (n : ℕ) where
  x : Bool → Fin n ⊕ Fin n → ℂ
  t : Bool → ℂ
  u : ℂ
  J : ℕ
  D : ℕ

namespace TorusCenters

variable (F : TorusCenters n)

def q (arc v w : Bool) : ThetaLimit n → ℂ
  | .x i => F.x arc i
  | .t => F.t arc
  | .u => F.u
  | .b => 2
  | .j => F.J
  | .c => (F.D : ℂ)⁻¹
  | .v => if v then 1 else 2
  | .w => if w then 1 else 2

def ℓ (arc v w : Bool) (i : ThetaLimit n) : ℂ :=
  Complex.log (F.q arc v w i) / tatePeriod

/-- The centers lie in the torus, with decay bounds for admissible monomials. -/
structure RegularSplit (k a s : ℝ) : Prop where
  ne (arc v w : Bool) (i) : F.q arc v w i ≠ 0
  small (arc v w : Bool) (i) : ‖F.ℓ arc v w i‖ ≤ k ^ 2
  decay (arc v w : Bool) (m) (fits : Fits arc k a m) :
    ‖monoEval m (F.q arc v w)‖ ≤ Real.exp (-(k ^ s / 2 * m .u))
  u_lower : Real.exp (-(5 / 4 * k ^ s)) ≤ ‖F.u‖
  u_upper : ‖F.u‖ ≤ Real.exp (-(3 / 4 * k ^ s))

lemma RegularSplit.exp {F : TorusCenters n} {k a s : ℝ} (h : F.RegularSplit k a s)
    (arc v w : Bool) (i : ThetaLimit n) :
    Complex.exp (tatePeriod * F.ℓ arc v w i) = F.q arc v w i := by
  rw [ℓ, mul_div_cancel₀ _ tatePeriod_ne_zero, Complex.exp_log (h.ne arc v w i)]

end TorusCenters

variable {extra : Bool} {k a : ℝ} {m m₂ : ThetaLimit n →₀ ℕ}

lemma band_nonneg (hk : 0 ≤ k) (q : ThetaLimit n) : 0 ≤ band extra k a q := by
  unfold band
  split_ifs <;> positivity

lemma band_mono (hk : 1 ≤ k) (ha : a ≤ 1 / 24) (q : ThetaLimit n) :
    band false k a q ≤ band true k a q := by
  have hk0 : 0 ≤ k := by linarith
  by_cases hc : q = .c
  · simpa [band, hc] using Real.rpow_nonneg hk0 (a / 8)
  by_cases hj : q = .j
  · simp [band, hj]
  simp only [band, ite_eq_right hc, hj, false_or, Bool.true_eq_false, ↓reduceIte]
  exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)

lemma Fits.add (h : Fits extra k a m) (h₂ : Fits extra k a m₂) :
    Fits extra k a (m + m₂) := by
  intro q
  rw [Finsupp.add_apply, Finsupp.add_apply, Nat.cast_add, Nat.cast_add, mul_add]
  exact add_le_add (h q) (h₂ q)

lemma Fits.arc (h : Fits false k a m) (hk : 1 ≤ k) (ha : a ≤ 1 / 24) : Fits true k a m :=
  fun q => (h q).trans (mul_le_mul_of_nonneg_right (band_mono hk ha q) (Nat.cast_nonneg _))

end Calibration
end OAI.NumberTheory.Transcendence.PadicSchanuel
