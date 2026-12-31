module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tuning the engine

Parameters and required inequalities for passive sensor contradiction.

We use many positive parameters; keep them undetermined, with explicit
errors that we just add until the end. Scalar checks in
a hyperreal setting will supply them.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open Real

structure Knobs where
  -- inputs (including rectangle PNT constant N)
  T : ℝ
  ε : ℝ
  B : ℝ
  C : ℝ
  δ : ℝ
  N : ℝ
  J : ℝ
  τ : ℝ
  -- adjustable
  s : ℝ
  ℓ : ℝ
  r : ℝ
  α : ℝ
  β : ℝ
  z : ℝ
  M : ℝ
  R : ℝ

namespace Knobs

variable (k : Knobs)

/-- Driver and payload thickness. Sensor thickness is r.
Both band width and ignition age slope use ℓ. -/
def a : ℝ := k.s / exp k.T

def tiny : ℝ := exp (-(10*k.T))

/-! ## Error accounting -/

def tail (u v : ℝ) : ℝ := v * exp (-((u/v)^2))

def roughness : ℝ := k.ℓ + tail k.B 10

def energy : ℝ := k.C * (2*k.s*k.a)

def price (r p : ℝ) : ℝ := k.C * r * (k.B / p)^4 * k.a * (2*k.s + k.B)

def noise : ℝ := 2*k.s*k.roughness + k.α * (tail k.M k.B + k.B*k.roughness)
  + 2*k.B*(k.ℓ*(2*k.s) + k.β)
  + k.z * k.price k.B k.ℓ / (k.ℓ*k.s)

def kick : ℝ := k.ℓ / k.s * (k.α/2)

def scale : ℝ := k.ℓ / (k.α/2)

def budget : ℝ := (k.α*k.B)^2 / k.z + (k.a*k.s + k.s*k.a)

def allowance : ℝ := k.s*k.energy + (k.s+k.s)*k.budget + k.s*(k.s+k.s)*k.a

def rect : ℝ := k.N * k.r * k.s * (exp (-k.T/2) + k.J^(-0.9 : ℝ))

def miss : ℝ := k.rect + (k.r*k.s) * (k.tiny / k.r)

def sensor : ℝ := k.C * (3*k.r^2 + k.B / k.J)

def err : ℝ := k.miss / k.ℓ + (k.sensor + k.a * (3*k.r) + k.budget)

def mass : ℝ := k.ℓ * (k.r / 3)

def area : ℝ := k.T * k.a * k.mass

def loss : ℝ := 4*k.r * (3*k.err) / k.mass

def drift : ℝ := k.scale * (k.J*k.loss + 2*k.r*(2*k.allowance / k.area))

def rate : ℝ := 2 * (2*k.r) / k.area

def power : ℝ := k.scale * k.allowance + k.ℓ * k.energy

def bill : ℝ := k.power + (k.price k.R 1 + (2*k.R)*k.energy)

def norm : ℝ := k.ℓ + ((k.B + 1) + k.B)

def opp : ℝ := k.δ + tail (k.r * √k.J) 10

/-- Heating cutoff error. First trim static to R/2,
then compare wound trim to wound original. -/
def leak : ℝ := (2 * tail (k.R/2) k.B) + tail k.R k.B

def slack : ℝ := 2 * (k.leak * (2*k.r)) + k.norm * k.tiny

def total : ℝ := k.drift + k.rate * k.bill + k.norm * k.opp + k.J * k.slack

end Knobs

/-- Scalar conditions. -/
structure Tune (k : Knobs) : Prop where
  big : 3 ≤ k.T
  radius : 1 ≤ k.B
  one : 1 ≤ k.C
  slack : 0 ≤ k.δ
  n : 0 < k.N
  j : 0 < k.J
  tau : k.τ ∈ Set.Icc (10*k.C) k.B
  s : 0 < k.s
  l : 0 < k.ℓ
  r : 0 < k.r
  alpha : 0 < k.α
  beta : 0 < k.β
  z : 0 < k.z
  m : 0 < k.M
  cap : 2 ≤ k.R
  short : k.ℓ ≤ 1/20
  clip : k.s ≤ k.α * k.M
  reach : (k.α*k.B)^2 ≤ k.β * (1/20 * k.s)
  noise : k.noise ≤ k.α/2
  margin : k.total < k.kick

theorem Knobs.tiny_pos (k : Knobs) : 0 < k.tiny := exp_pos _

theorem Knobs.tail_pos (u : ℝ) {v} (h : 0 < v) : 0 < tail u v := mul_pos h (exp_pos _)

namespace Tune

variable {k : Knobs} (h : Tune k)
include h

theorem b : 0 < k.B := zero_lt_one.trans_le h.radius

theorem c : 0 < k.C := zero_lt_one.trans_le h.one

theorem t : 0 < k.T := lt_of_lt_of_le (by norm_num) h.big

theorem a : 0 < k.a := div_pos h.s (exp_pos _)

theorem mass : 0 < k.mass := mul_pos h.l (div_pos h.r (by norm_num))

theorem area : 0 < k.area := mul_pos (mul_pos h.t h.a) h.mass

theorem scale : 0 < k.scale := div_pos h.l (half_pos h.alpha)

theorem energy : 0 < k.energy := mul_pos h.c (mul_pos (mul_pos (by norm_num) h.s) h.a)

theorem budget : 0 < k.budget :=
  add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) h.z.le)
    (add_pos (mul_pos h.a h.s) (mul_pos h.s h.a))

theorem allowance : 0 < k.allowance := by
  unfold Knobs.allowance
  positivity [h.s, h.energy, h.budget, h.a]

theorem rect : 0 < k.rect := by
  unfold Knobs.rect
  positivity [h.j, h.n, h.r, h.s]

theorem miss : 0 < k.miss :=
  add_pos h.rect (mul_pos (mul_pos h.r h.s) (div_pos k.tiny_pos h.r))

theorem sensor : 0 < k.sensor := by
  unfold Knobs.sensor
  positivity [h.r, h.b, h.c, h.j]

theorem err : 0 < k.err := by
  unfold Knobs.err
  positivity [h.l, h.sensor, h.a, h.r, h.budget, h.miss]

theorem loss : 0 < k.loss := by
  unfold Knobs.loss
  positivity [h.err, h.mass, h.r]

theorem rate : 0 < k.rate := by
  unfold Knobs.rate
  positivity [h.r, h.area]

theorem price {r p : ℝ} (hr : 0 < r) (hp : 0 < p) : 0 < k.price r p := by
  unfold Knobs.price
  positivity [h.b, h.c, h.a, h.s]

end Tune

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
