module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Width
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits
public import OAI.NumberTheory.Transcendence.VolumeComparison.Clock
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireProducts


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates

open VolumeComparison Filter

/-- Charge condition (usually J=1, t=step). -/
def At (F : ThermalInput) (J : ℝ) := ∀ᶠ i in F.b.U, F.b.t i ≤ J * F.b.step i

/-- Budget to use with Polished. -/
def rad (J N k η : ℝ) (n : ℕ) : ℝ :=
  8 * J * (N+1) * (η / k) * uMac k n

/-- Explicit growth profiles at inner and outer boundaries then
gain a factor η (at the outer, even η/k) by `rad`.
Here record the input estimates on modes and widths. -/
structure Choir : Prop where
  crew_page {k A : ℝ} (hk : 1 ≤ k) (n : ℕ) {X : Type} [Finite X] [Nonempty X]
    (h : Real.log (Nat.card X) ≤ A * Real.log k) :
    Crew VolumeComparison.tick atTop k (signal k n) A (pageReg Nat.succ n X)
  crew_modes {k : ℝ} (hk : 2 ≤ k) (η : ℝ) (n : ℕ) :
    Crew VolumeComparison.tick atTop k (signal k n) 1 (modes k η n Nat.succ)
  powered_modes (k η : ℝ) (n : ℕ) {ι : Type} (B : ι → ℕ) :
    Powered 2 (modes k η n B)
  tones_step {k η : ℝ} (hk : 1 < k) (he : 0 < η) (n : ℕ) :
    ∀ᶠ b in atTop, VolumeComparison.tick b * count k η n Nat.succ b ∈
      Set.Ico (η * (signal k n / k)) (2*η * (signal k n / k))
  rad_raw (J N : ℝ) {k : ℝ} (hk : 1 < k) (η : ℝ) (n : ℕ) :
    rad J N k η n / (√2)^n = (8 / √2 * J * (N+1)) * η * √(Real.log k)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates
