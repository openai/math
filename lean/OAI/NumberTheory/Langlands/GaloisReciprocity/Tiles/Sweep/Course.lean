module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.API

/-!
# The sweep course

Sweep levels/test stations in a convenient format.
The station has been narrowed to a very tight interval, making each
lane across a matched pair useful for relaying (with a bill to pay).
The station as a whole pays for it.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

open Analysis.Langlands ArithmeticGeometry.Langlands
open Logic.Langlands.Pulse Real Pack

structure Map where
  w : ℝ
  z : ℝ
  mass : ℝ
  station : Finset Nat.Primes

namespace Map
variable {N : ℕ} (m : Map)

def low (i : Fin N) : Band := ⟨i.val * (6*m.w), m.w, 1⟩
def center (T : ℝ) (i j : Fin N) := T + (m.low i).t - (m.low j).t
def region (T : ℝ) (i j : Fin N) :=
  band (m.center T i j - m.w) (m.center T i j + 2*m.w)

variable {K : Type} [NormedField K]

/-- Layers revealed at the other slots when starting at i,
in the forward reveal order. -/
def turn (k p : ℕ) (j : Fin N) := if p ≤ j.val then k else k+1

structure Key (T : ℝ) (phase : PhaseBase K) (s : Seq K)
    (N : ℕ) (a : Pad K) (k : ℕ) (θ : Fin a.digits → K) : Prop where
  permits : a.permits θ
  reads : ∀ p ∈ m.station, Reads a phase (s p 1) θ k
  stops (i j : Fin N) (h : i ≠ j) :
    ∃ bad : Finset Nat.Primes, Pack.mass bad ≤ m.w / (2*N) ∧
      ∀ p ∈ m.region T i j, p ∉ bad → a.stops phase (s p 1) θ (turn k i.val j)

structure Good (T : ℝ) : Prop where
  width : 0 < m.w
  small : m.w ≤ 1/100
  time : m.z ∈ Set.Icc T (T+m.w)
  fee : 1 ≤ m.mass
  fee' : m.mass ≤ exp T
  zone : m.station ⊆ band T (T+m.w)
  weight : 0 < Pack.mass m.station

end Map

variable {K : Type} [NormedField K] [Scope] [Clock]

structure Track (T : ∀ [Tick], ℝ) (m : ∀ [Tick], Map) : Prop where
  big : Huge (glim T)
  good : Often (m.Good T)
  width : Moderate rate (glim m.w⁻¹)
  rise : Negligible fuel (glim m.mass⁻¹)
  duty : Negligible fuel (glim (m.mass / exp T))
  purse : Negligible fuel (glim (m.mass * Pack.mass m.station)⁻¹)
  match' (p : ∀ [Tick], Nat.Primes) (hp : Often (p ∈ m.station)) :
    Negligible rate (glim (m.z - log p.val))

structure Course (T : ∀ [Tick], ℝ) (phase : PhaseBase K) (s : Seq K) (N : ℕ)
    (a : ∀ [Tick], Pad K) (m : ∀ [Tick], Map) : Prop extends Track T m where
  valid : Often a.Valid
  layers : Moderate base (glim (fun [Tick] => (a.layers:ℝ)))
  keys : Often (∀ k, k < a.layers → ∃ θ, m.Key T phase s N a k θ)

omit [Clock] in
lemma course_key {T : ∀ [Tick], ℝ} {phase : PhaseBase K} {s : Seq K} {N : ℕ}
    {a : ∀ [Tick], Pad K} {m : ∀ [Tick], Map}
    (h : Often (∀ k, k < a.layers → ∃ θ, m.Key T phase s N a k θ))
    {k : ∀ [Tick], ℕ} (hk : Often (k < a.layers)) :
    ∃ θ : ∀ [Tick], Fin a.digits → K, Often (m.Key T phase s N a k θ) :=
  Often.choose (by pulse [h,hk] with h g; exact h k g)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
