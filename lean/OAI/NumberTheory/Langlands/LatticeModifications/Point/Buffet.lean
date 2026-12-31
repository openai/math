module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip

/-!
# Finances of the two-temperature bake

Take K = c·B, W = q·B. Thus it is enough to reach the extra room
(Kⁿ growing like Bⁿ), and pay the low loss out of the long cold stake.

Units: ρ = depth times vertical parameter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

structure Buffet where
  n : ℕ -- dimension
  N : ℝ -- chunk count
  Z : ℝ
  hot : ℝ
  γ : ℝ -- room radius / cold hearing depth unit
  c : ℝ
  q : ℝ
  B : ℝ

namespace Buffet
variable (b : Buffet)

def W := b.q * b.B
def D := b.B ^ (2*b.n+4)
def δ := b.B⁻¹ ^ (b.n+1)
def τ := b.B⁻¹ ^ (2*b.n+6)
def get := b.c * b.B

def salary := b.B * b.hot
def cap := b.N * (b.Z * b.q + b.D)
def trim := b.N * (b.Z * b.q + 1)

def ask (ρ : ℝ) := ρ * b.salary
def cold (ρ : ℝ) := ρ * b.salary * b.D
def ceiling (ρ : ℝ) := ρ * b.B * b.cap
def floor (ρ : ℝ) := ρ * b.B * b.trim
def room (ρ : ℝ) := b.γ * (b.D * ρ)

def fee (ρ : ℝ) := Insertion.raise b.δ (b.ask ρ)
def long (ρ : ℝ) := Insertion.raise b.δ (b.cold ρ)

structure Clean : Prop where
  count : 0 < b.N
  tension : 0 < b.Z
  hot : 0 < b.hot
  room : 0 < b.γ
  large : 0 < b.c
  width : 1 ≤ b.q

structure Good : Prop extends b.Clean where
  largeB : 2 ≤ b.B

def scale (x : ℝ) := {b with B := x}

end Buffet
end OAI.NumberTheory.Langlands.LatticeModifications.Point
