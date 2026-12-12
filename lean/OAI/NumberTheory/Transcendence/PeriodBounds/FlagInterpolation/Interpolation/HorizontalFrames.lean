module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AnalyticFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FrameChoices
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts

open Filter Set Metric
open scoped Topology Matrix.Norms.Frobenius
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {Ω I : Type}

open OAI.NumberTheory.Transcendence.MumfordTate.Spec (Pairing)
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Matrix
open scoped ContDiff

variable [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I ℂ
local notation "disk" => closedBall (0:ℂ) 1

/-- Central basis, Euclidean orthonormal, adapted. -/
def Center (F : ℂ → Tape ℂ I) (p : I → ℤ) (U : Mat) : Prop :=
  Uᴴ * U = 1 ∧ Shows (F 0) p U

/-- Slow transverse motion on unit disk. We give the derivative
estimate in the form of a based lift (at each point): an ambient
matrix curve representing the motion, holomorphic, derivative
bounded by e, and in fact moving the flag on the whole disk
through matrices e-close to identity. -/
structure Slow (F : ℂ → Tape ℂ I) (e : ℝ) : Prop where
  horizontal (z) (hz : z ∈ disk) : ∀ᶠ w in 𝓝 z, Horizontal F w
  lift (z) (hz : z ∈ disk) : ∃ L : ℂ → Mat,
    L z = 1 ∧ AnalyticAt ℂ L z ∧ ‖deriv L z‖ ≤ e ∧
    ∀ w ∈ disk, ∀ᶠ y in 𝓝 w, ‖L y - 1‖ ≤ e ∧ push (L y) (F z) = F y

/-- Smooth normalized frame. Also collects horizontality (for
convenience), and the bounds used later. -/
structure Steady (F : ℂ → Tape ℂ I) (p : I → ℤ) (B : Pairing I)
    (g : SchwarzBounds.Gauge I) (C : ℝ) : Prop where
  smooth (z) (hz : z ∈ disk) : ContDiffAt ℝ ∞ (fun w => (g w).val) z
  normalized (z) (hz : z ∈ disk) :
    ∀ᶠ w in 𝓝 z, Horizontal F w ∧ IteratedPeriods.PolarizedFlagFrame B (F w) p (g w).val
  norm (z) (hz : z ∈ disk) : ‖(g z).val‖ ≤ C
  inv (z) (hz : z ∈ disk) : ‖(g z)⁻¹.val‖ ≤ C
  rate (z) (hz : z ∈ disk) (v) : ‖fderiv ℝ (fun w => (g w).val) z v‖ ≤ C * ‖v‖

variable {u : Ultrafilter Ω}

/-- A family of steady frames. -/
def Camera (u : Ultrafilter Ω) (F : Ω → ℂ → Tape ℂ I) (p : I → ℤ)
    (g : Ω → SchwarzBounds.Gauge I) : Prop :=
  ∃ C, ∀ᶠ i in u, ∃ B, Steady (F i) p B (g i) C

def zoomFlag (d : Ω → I → ℝ) (r : Ω → ℝ) (F : Ω → ℂ → Tape ℂ I)
    (i : Ω) (z : ℂ) : Tape ℂ I :=
  push (scaleD (d i))⁻¹ (F i (r i * z))

def zoomRate (D : Mat) (r : ℝ) : ℝ :=
  r * ‖D‖ * ‖D⁻¹‖

/-- Radius `exp(-c S)`. -/
def zoom (S : LogScale u) (c : ℝ) (i : Ω) : ℝ := Real.exp (-c * S.height i)

/-- Conclusions for the zoomed family. -/
structure Portrait (u : Ultrafilter Ω) (N : ℕ) (F : Ω → ℂ → Tape ℂ I)
    (E : Ω → ℝ) : Prop where
  decays : Tendsto E u (𝓝 0)
  slow : ∃ C, ∀ᶠ i in u, Slow (F i) (C * E i)
  centers : ∃ p, InScale N p ∧ ∃ U : Ω → Mat, ∀ᶠ i in u, Center (F i) p (U i)
  build {p} {U : Ω → Mat} (hu : ∀ᶠ i in u, Center (F i) p (U i)) :
    InScale N p ∧ ∃ g, Camera u F p g ∧
      ∃ C, ∀ᶠ i in u, (g i 0).val = U i ∧
        ∀ z ∈ disk,
          AnalyticAt ℝ (fun w => (g i w).val) z ∧
          ∀ v, ‖fderiv ℝ (fun w => (g i w)⁻¹.val) z v‖ ≤ C * ‖v‖

def Tracking : Prop :=
  ∀ {Ω I : Type} [Fintype I] [DecidableEq I]
    {u : Ultrafilter Ω} {N : ℕ} {F : Ω → ℂ → Tape ℂ I}
    {K : LogScale u} {w d} {S : LogScale u} {b c},
    Scene u N F → ComparableFrames K w d → Pitch K b S → 0 < b → 0 < c →
    Portrait u N (zoomFlag d (zoom S c) F)
      (fun i => zoomRate (scaleD (d i)) (zoom S c i))

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts
