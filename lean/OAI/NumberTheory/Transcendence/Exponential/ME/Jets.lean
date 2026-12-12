module

public import OAI.NumberTheory.Transcendence.Exponential.ME.State
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Arithmetic jets

Power series used to expand along normalized arcs.
Defined purely algebraically; in particular compatible with automorphisms of ℂ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.FrameState

open PowerSeries

variable (F : FrameState)

/-- Recurrence for frame coefficients. -/
def step (n : ℕ) (w : ℂ × ℂ) : ℂ × ℂ :=
  let x := (6*(n:ℂ)+1) * w.1
  let y := (6*(n:ℂ)-1) * w.2
  let d : ℂ := 6 * (n+1)
  ((-F.b * x - F.a * y) / d, (-(F.a^2) * x - F.b * y) / d)

def pair : ℕ → ℂ × ℂ
  | 0 => (F.x, F.y)
  | n+1 => F.step n (pair n)

def aSeries : PowerSeries ℂ := C F.a
def bSeries : PowerSeries ℂ := C F.b + C (F.b^2 - F.a^3) * X
def xSeries : PowerSeries ℂ := PowerSeries.mk fun n => (F.pair n).1
def ySeries : PowerSeries ℂ := PowerSeries.mk fun n => (F.pair n).2

variable {k d L : ℕ}

def colSeries (c : Col k d) : PowerSeries ℂ :=
  c.val F.aSeries F.bSeries F.xSeries F.ySeries

def testSeries (P : ArrayCoeff k d L) (r : ℕ) : PowerSeries ℂ :=
  ∑ c, C (P.test r c : ℂ) * F.colSeries c

variable (σ : ℂ ≃ₐ[ℚ] ℂ)

lemma map_pair (n : ℕ) :
    (F.map σ).pair n = (σ (F.pair n).1, σ (F.pair n).2) := by
  induction n with
  | zero => simp [pair, map]
  | succ n ih =>
    rw [pair, pair, ih]
    simp [step, map, map_ofNat]

local notation "ρ" => PowerSeries.map (σ : ℂ →+* ℂ)

lemma map_colSeries (c : Col k d) : ρ (F.colSeries c) = (F.map σ).colSeries c := by
  have hx : ρ F.xSeries = (F.map σ).xSeries := by
    ext; simp [xSeries, coeff_map, map_pair]
  have hy : ρ F.ySeries = (F.map σ).ySeries := by
    ext; simp [ySeries, coeff_map, map_pair]
  unfold colSeries Col.val
  simp only [map_mul, map_pow, hx, hy]
  simp [aSeries, bSeries, map]

lemma map_testSeries (P : ArrayCoeff k d L) (r : ℕ) :
    ρ (F.testSeries P r) = (F.map σ).testSeries P r := by
  simp [testSeries, map_colSeries]

lemma map_coeff_testSeries (P : ArrayCoeff k d L) (r n : ℕ) :
    σ (coeff n (F.testSeries P r)) = coeff n ((F.map σ).testSeries P r) := by
  rw [← map_testSeries, coeff_map]
  rfl

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.FrameState
