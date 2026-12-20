module

public import OAI.NumberTheory.RankCircuits.Analytic.Marker
public import OAI.NumberTheory.RankCircuits.Sharp.Batch
public import OAI.NumberTheory.RankCircuits.Analytic.PNT

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Analytic

open DeskTheory Sharp Real NumberField Module Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {S : Scene}

/-- Entropy estimates at fixed order — no Destruction needed. -/
structure Caps (P : Setup F S) (ι : K →+* F) (m : ℕ) (T : ℝ) : Prop where
  /-- Side-exp(w) box, centered at zero. -/
  cube (x : Batch P K) (b : Band) (ratio : b.b ≤ 2*b.a)
      (tag : x.Tagged ι b m) (w : ℝ) (hw : x.Cube w) :
    x.e ≤ finrank ℚ K * (w + T * exp (-w) - rdLog K / 2) - m*b.ell
  /-- RMS constraints. -/
  rms (x : Batch P K) (b : Band) (ratio : b.b ≤ 2*b.a)
      (tag : x.Tagged ι b m) (w : Arch K → ℝ)
      (hw : ∀ a σ, RMS (fun i ↦ har σ (x.signal a i)) (exp (w σ))) :
    x.e ≤ (∑ σ, (w σ + T * exp (-w σ) + HR.gaussianVol - rdLog K / 2)) - m*b.ell

/-- Coarse input at a single approximate shape and dyadic orders. -/
def Coarse (P : Setup F S) (ι : K →+* F) : Prop :=
  ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ m : ℕ, (∃ k : ℕ, m = 2^k) →
    exp (0.4*t) ≤ m → (m : ℝ) ≤ 2 * exp (t/2) →
    ∀ᶠ w : ℝ in atTop,
      ∃ b : Band, ∃ x : Batch P K,
        |b.a - exp t| ≤ exp (-2*t) ∧
        |b.b - 1.5 * exp t| ≤ exp (-2*t) ∧
        x.Cube w ∧ x.Tagged ι b m ∧
        finrank ℚ K * (w - rdLog K / 2) - m*b.ell - exp (-t) ≤ x.e ∧
        x.excess b m ≤ C * m^2 * exp (-t) * t

/-- Output, uniform on compacta. -/
def Calibrated (P : Setup F S) (ι : K →+* F) : Prop :=
  ∀ (m : ℕ) (δ B ε : ℝ), 0 < m → 0 < δ → 0 < ε →
    ∀ᶠ w : ℝ in atTop,
      ∀ (b : Band), δ ≤ b.a → b.a ≤ B → b.b ≤ 2*b.a → δ ≤ b.b - b.a →
      ∀ (x : Batch P K), x.Cube w → x.Tagged ι b m →
        m^2 * b.target K - ε * (1 + |x.e - finrank ℚ K * w|) ≤ x.excess b m

/-- Package of consequences of Pressure. -/
class Destruction (P : Setup F S) : Prop where
  caps {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (ι : K →+* F) (m : ℕ) : ∃ T : ℝ, 0 ≤ T ∧ Caps P ι m T
  eliminate {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (ι : K →+* F) :
    Coarse P ι → Calibrated P ι ∧ PNT.Effective

end OAI.NumberTheory.RankCircuits.Analytic
