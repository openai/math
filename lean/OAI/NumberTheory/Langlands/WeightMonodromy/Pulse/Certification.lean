module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Digits
public import OAI.NumberTheory.Langlands.MeasureDefs
public import OAI.NumberTheory.Langlands.WeightMonodromy.Slots
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Finite pressure certification API

Input to unified entropy interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN NumberField Real Filter ArithmeticIntersections

/-- Data of the target geometries and the zoom laboratory, with transfer map.

All temperatures measured in actual geometric units (the transfer includes
generic dilation if needed). `c > 0` is total Grad/height weight used, so smaller `c`
means higher fee to transfer markers. We only need `ι` up to two elements.
`geo none` is zoom; `geo (some i)` target `i`. -/
structure Relay (ι : Type) where
  geo : Option ι → Geo finiteKit
  c : ℝ
  transfer {A : Lab finiteKit} :
    (∀ i, State (geo (some i)) A) → State (geo none) A

variable {ι : Type}

/-- Slot data (`K`: coefficient field). -/
abbrev Channels (L : Relay ι) (K : GField) := ∀ i, Slots (L.geo i) K

def δ (R H : ℝ) : ℝ := (R ^ 10000 * H)⁻¹

def V (K : GField) (R M : ℝ) : ℝ := log R + log (rootDiscr K) + log M

def OneLabel {G : Type} (J : Band G) : Prop :=
  ∃ g, ∀ ⦃s l⦄, (s, l) ∈ J → l = g

/-- Candidate cost in all laboratories (`t` is quadratic price density). -/
def fee {G : Geo finiteKit} {A : Lab finiteKit} (t : ℝ) (x : State G A) :=
  lon x + t * dist x 0 ^ 2

variable {L : Relay ι} {K : GField}

/-- Pressure estimate of error at most `k² E/c`, for one short band `J`,
reading the tile literal through depth `k` with ramp top `H`.

`q` on the tested prefix `r` in the zoom receives displacements of the transferred
tuple `y` on the entire tile (transfer to any further prefix state `z`).
Its budget therefore controls a joint reading. -/
def Estimate (S : Channels L K) (p : Nat.Primes) (J : Band K.G)
    (H t : ℝ) (k n r : ℕ) (hr : r ≤ n) (E : ℝ) : Prop :=
  let X := ALab.ofFinite (Word K p n)
  let Y := ALab.ofFinite (Word K p r)
  let f : Lab.Map X.lab Y.lab := ⟨shorten hr, trivial⟩
  ∀ (y : ∀ i, State (L.geo (some i)) X.lab) (P ρ : ℝ),
    (∀ i, LowAll (y i) 0) →
    (∀ i, ((S (some i)).ramp J Set.univ k H).Reads (y i) OKMod.rep) →
    (∀ i, fee t (y i) ≤ P) →
    (∀ i, disp X (.id _) (y i) (y i) ≤ ρ) →
    ∃ q : State (L.geo none) Y.lab,
      LowAll q 0 ∧ ((S none).ramp J Set.univ k H).Reads q OKMod.rep ∧
      fee t q ≤ P + k^2 * E / L.c ∧
      ∀ z, disp Y (.id _) q z ≤ 2 * (ρ + disp Y f (L.transfer y) z)

/-- Uniform full and prefix estimates, with absolute constant `C`,
at parameter `R` sufficiently large. `many` permits many-label requests. -/
def Certified (C R : ℝ) (S : Channels L K) (p : Nat.Primes) (many : Prop) (k : ℕ) : Prop :=
  ∀ (J : Band K.G) (s M H : ℝ) (n : ℕ),
    let Lp := log (p : ℕ)
    let B := n * Lp / k
    let v := V K R M
    let u := exp s
    J ≤ Band.Ico (s - 1/8) s → J.PiecesLE M → (many ∨ OneLabel J) →
    1 ≤ M → v ≤ R → k ≤ n → B ≤ R →
    R*k*u / 4 ≤ H*L.c → H*L.c ≤ 4*R*k*u →
    Estimate S p J H (δ R H) k n n le_rfl
      (B * J.cost + C * K.d * u * (v + log R ^ 8)) ∧
    ∀ (r : ℕ) (hr : r ≤ n), k ≤ r → r * Lp / k + C*v ≤ B →
      Estimate S p J H (δ R H) k n r hr
        ((r * Lp / k + C*v)*J.cost + K.d * u / R^2)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
