module

public import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

/-- Game-global parameters. -/
structure Recipe where
  rank : Bool
  N : ℕ
  η : ℝ
  pos : 1 ≤ N
  test : rank = false → N = 1
  jitter : 0 < η
  small : η ≤ 1/10
  integer : ∃ k : ℕ, η = (2 * k : ℝ)⁻¹

namespace Recipe
variable (d : Recipe)

theorem casts : 1 ≤ (d.N : ℝ) := by exact_mod_cast d.pos

def fee : ℝ := if d.rank then d.η^2 else 1

end Recipe

/-- Data for one slot, before realization in station.
`x` is log-frequency left endpoint. `ℓ` length.
`m` weight. `C` clip. `b` bank. `σ` sign. -/
structure Strip where
  x : ℝ
  ℓ : ℝ
  m : ℝ
  C : ℝ
  b : ℝ
  σ : ℝ
  pos : 0 < ℓ
  short : ℓ ≤ 1/10
  weight : 0 < m
  clip : 0 < C
  bank : 1000 * (1+C) ≤ b
  sign : σ = 1 ∨ σ = -1

namespace Strip

variable (q : Strip)

/-- Left frequency. -/
def s := exp q.x

def band := Set.Ioc q.x (q.x + q.ℓ)

/-- Thickness coefficient, i.e. actual thickness / ε. -/
def amp := 8 * q.b * q.m * √q.s

def taxLog (d : Recipe) := log (2 * d.N / (d.η * q.ℓ))

def tail := ((1+q.C)^2)⁻¹

def diag (d : Recipe) := q.ℓ * (q.b*q.m)^2 * q.taxLog d

def lin (d : Recipe) := q.ℓ * q.m * q.b * (q.b/d.N + q.tail + √d.η)

def cost (d : Recipe) := d.N * q.diag d + q.lin d + d.fee

theorem bank_one : 1 ≤ q.b := by cash [q.bank, q.clip]
theorem s_pos : 0 < q.s := exp_pos _
theorem amp_pos : 0 < q.amp := by cash [q.bank_one, q.weight, q.s_pos] unfold [amp]
