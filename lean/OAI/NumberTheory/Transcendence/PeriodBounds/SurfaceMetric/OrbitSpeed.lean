module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpeedTests


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Pilot

open Filter Matrix NormedSpace
open scoped Topology ENNReal Matrix.Norms.Frobenius

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "X" => ComplexState A t ι
local notation "F" => Matrix ι ι ℂ

def Axes (x : X) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ i j,
    streak x (single i j 1) ≤ ENNReal.ofReal B ∧
    streak x (single i j Complex.I) ≤ ENNReal.ofReal B

def Tangent (v : F) (g : ℝ → F) : Prop :=
  g 0 = 1 ∧ HasDerivAt g v 0

def loss (ι : Type) [Fintype ι] : ℝ := 2 * (Fintype.card ι : ℝ)^2

structure Test : Prop where
  straight (v : F) : Tangent v (fun s => 1 + s • v)
  curved (v : F) : Tangent v (fun s => exp (s • v))
  valid (v : F) (g : ℝ → F) (hg : Tangent v g) : ∀ᶠ s in 𝓝 (0 : ℝ), g s ∈ general
  reads (x : X) (hx : OrbitLip x) (v : F) (g : ℝ → F) (hg : Tangent v g) :
    ∃ r : ℝ, 0 ≤ r ∧ streak x v = ENNReal.ofReal r ∧
      Tendsto (fun s => dist (x.wire (g s)) x / |s|) (𝓝[≠] 0) (𝓝 r)
  toAxes (x : X) (B : ℝ) : OrbitBound x B → Axes x B
  ofAxes (x : X) (B : ℝ) : Axes x B → OrbitBound x (loss ι * B)
  growth (x : X) (c k : ℝ) (hk : 1 ≤ k) :
    Axes x (Real.exp (c * k)) → OrbitBound x (Real.exp ((|loss ι| + c) * k))

def Tests : Prop :=
  ∀ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
    {ι : Type} [Fintype ι] [DecidableEq ι], Test (A := A) (t := t) (ι := ι)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Pilot
