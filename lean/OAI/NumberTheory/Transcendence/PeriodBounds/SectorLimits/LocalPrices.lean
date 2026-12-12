module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.LocalPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.SectorCut

/-!
## Local scored prices

*p-adic Schanuel* §7.3. Formula, including the extension by taking limits
of attainable scores.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open ExactCosts Arith Filter Topology
attribute [local instance] Arith.primes_fact

variable {S X : Type} {v : RPlace} {t : ℝ}

/-- Local scored price: supremum using full histograms at each
position, written as infimum of upper bounds. -/
def bid [Fintype X] [Nonempty X] (P : Warm v t) (L : Layout Plane X)
    (T : X → completedAt v) (s : X → ℝ) :=
  sInf {b : ℝ | ∀ n, 0 < n → ∀ q : Sector L n, piece q T ≠ 0 →
    P.log (L.pow n) (piece q T) + total s n (sample q) ≤ n * b}

def chip {L : Layout S X} (u : CoordinateExponents L) (fine : Set S) (T : X → completedAt v) {n : ℕ}
    (w z : Fin n → X) : completedAt v :=
  if ∀ i, sectorRule u fine i w z then tpow T n z else 0

abbrev LocalUnitFactors (L : Layout S X) (v : RPlace) :=
  ∀ i : S, L.Leg i → (completedAt v)ˣ

def tones {L : Layout S X} (t : ℝ) (d : LocalUnitFactors L v) : CoordinateExponents L :=
  fun i j => t * Real.log ‖(d i j : completedAt v)‖

def luminous [Fintype S] {L : Layout S X} (d : LocalUnitFactors L v)
    (T : X → completedAt v) (x : X) :=
  T x * ∏ i, (d i (L.coord i x) : completedAt v)

structure Effects [Fintype S] [Fintype X] [Nonempty X] (P : Warm v t) (L : Layout S X)
    (pos : S → Plane) (T : X → completedAt v) : Prop where
  luminous_ne (d : LocalUnitFactors L v) : luminous d T ≠ 0
  cost (d : LocalUnitFactors L v) :
    P.log (L.map pos) (luminous d T) = bid P (L.map pos) T (stain (tones t d))
  gap (u u' : CoordinateExponents L) :
    bid P (L.map pos) T (stain u) - bid P (L.map pos) T (stain u') ≤
      ⨆ x, stain u x - stain u' x
  tends (u : CoordinateExponents L) {ι : Type} (l : Filter ι) (d : ι → LocalUnitFactors L v)
    (h : ∀ i j, Tendsto (fun a => tones t (d a) i j) l (𝓝 (u i j))) :
    Tendsto (fun a => P.log (L.map pos) (luminous (d a) T)) l
      (𝓝 (bid P (L.map pos) T (stain u)))
  sectors (u : CoordinateExponents L) (fine : Set S) (b : ℝ) :
    bid P (L.map pos) T (stain u) ≤ b ↔
      ∀ n, 0 < n → ∀ w : Fin n → X, chip u fine T w ≠ 0 →
      P.log ((L.map pos).pow n) (chip u fine T w) + total (stain u) n w ≤ n * b

structure LocalPriceLaws : Prop where
  effects {S X : Type} [Fintype S] [Fintype X] [Nonempty X] {v : RPlace} {t : ℝ}
      (P : Warm v t) (L : Layout S X) (pos : S → Plane)
      (T : X → completedAt v) (hne : T ≠ 0) :
    Effects P L pos T
  approximate {S X : Type} (L : Layout S X) (v : RPlace) (t : ℝ) (ht : 0 < t)
      (u : CoordinateExponents L) :
    ∃ d : ℕ → LocalUnitFactors L v, ∀ i j, Tendsto (fun n => tones t (d n) i j) atTop (𝓝 (u i j))

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
