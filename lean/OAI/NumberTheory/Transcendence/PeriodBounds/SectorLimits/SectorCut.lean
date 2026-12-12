module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Thermal

/-!
# Sector formulas

*Arithmetic estimates*, B7. We allow mixing: prescribe scores on each leg,
record all totals, **and** refine by basis counts at any subset
of the legs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

variable {S X : Type}

/-- Scores per leg on basis vectors. -/
abbrev CoordinateExponents (L : Layout S X) := ∀ i : S, L.Leg i → ℝ

def swatch {L : Layout S X} (u : CoordinateExponents L) (i : S) (x : X) : ℝ := u i (L.coord i x)

def stain [Fintype S] {L : Layout S X} (u : CoordinateExponents L) : X → ℝ := ∑ i, swatch u i

def counts (L : Layout S X) {n : ℕ} (i : S) (w : Fin n → X) (j : L.Leg i) : ℝ :=
  ∑ a, if L.coord i (w a) = j then (1 : ℝ) else 0

variable {L : Layout S X} (u : CoordinateExponents L)

def sectorRule (fine : Set S) {n : ℕ} (i : S) (w z : Fin n → X) : Prop :=
  total (swatch u i) n w = total (swatch u i) n z ∧
  (i ∈ fine → counts L i w = counts L i z)

def foil (fine : Set S) {n : ℕ} (w z : Fin n → X) : ℂ :=
  if ∀ i, sectorRule u fine i w z then 1 else 0

/-- Sector of w, unweighted projection. -/
def panel (fine : Set S) (T : X → ℂ) {n : ℕ} (w : Fin n → X) :=
  foil u fine w * tpow T n

/-- Cold & thermal supremum formulas, including the two standard
choices of sectors. -/
structure Facets : Prop where
  additive {S X : Type} [Fintype S] (L : Layout S X) (u : CoordinateExponents L) :
    IsScore L (stain u)
  thermal {S X : Type} [Fintype S] [Fintype X] [Nonempty X]
    (L : Layout S X) (u : CoordinateExponents L) (fine : Set S) (pos : S → Plane)
    (T : X → ℂ) (hne : T ≠ 0) {t : ℝ} (P : Thermal t) (b : ℝ) :
    P.log (L.map pos) (weigh t T (stain u)) ≤ b ↔
    ∀ n : ℕ, 0 < n → ∀ w : Fin n → X, panel u fine T w ≠ 0 →
      P.log ((L.map pos).pow n) (panel u fine T w) +
        total (stain u) n w ≤ n * b
  cold {S X : Type} [Fintype S] [Fintype X] [Nonempty X]
    (L : Layout S X) (u : CoordinateExponents L) (fine : Set S) (pos : S → Plane)
    (T : X → ℂ) (hne : T ≠ 0) (v : Profile) (b : ℝ) :
    fee v (L.map pos) T (stain u) ≤ b ↔
    ∀ n : ℕ, 0 < n → ∀ w : Fin n → X, panel u fine T w ≠ 0 →
      Real.log (v.ρ ((L.map pos).pow n) (panel u fine T w)) +
        total (stain u) n w ≤ n * b

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
