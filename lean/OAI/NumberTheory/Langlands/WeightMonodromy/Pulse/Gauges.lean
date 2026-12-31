module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Burst
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Words
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.FullPrice
public import OAI.NumberTheory.Langlands.WeightMonodromy.Geometry

/-!
# Numeric gauges of pulse construction

These descriptions need no reference to particular templates,
lab states, deals, etc. Used in standalone specifications.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle
open Template Slots

/-- Valid temperature for full-band prices. -/
structure Temp (X : ℝ) (W : Web) (H : ℝ) : Prop where
  pos : 0 < H
  lo : X⁻¹ ≤ W.δ * H
  hi : W.δ * H ≤ 1

structure Source (W : Web) (K : GField) : Prop where
  full : FullPrice (W.B W.z) W.p
  split : Nonempty (CRT K W.p)

def credit (X : ℝ) (W : Web) (K : GField) (H h : ℝ) :=
  K.d * W.L * (chi W.δ (H-h) - 3 * X⁻¹ ^ 100 * H)

def layerLoss (X : ℝ) (W : Web) (K : GField) (H : ℝ) :=
  K.d * W.L * (3 * X⁻¹ ^ 100 * H)

def scanCost (X : ℝ) (W : Web) (K : GField) (H h : ℝ) (l r e : ℕ) (loss : ℝ) :=
  loss + bill W K h e + X⁻¹ ^ 100 * bill W K h r + l * layerLoss X W K H

def boost (X : ℝ) (m : ℕ) (H : ℝ) :=
  H * weight X m * Real.exp ((m:ℝ)*drift X)

def feed (X : ℝ) (m : ℕ) (H : ℝ) := boost X m H / m

def castWidth (U : ℝ) (m : ℕ) (w : ℝ) :=
  ((m:ℝ)+1) * (w + 36 * log U)

def castFee (X : ℝ) (W : Web) (K : GField) (m : ℕ) (U H : ℝ) :=
  X ^ 5000 * (m * (K.d * chi W.δ (boost X m H) / U))

variable {K : GField} {p : ℕ} [Fact p.Prime]

structure Ladder (X : ℝ) (m : ℕ) (σ : K →+* Cp p) (J I : Band K.G) : Prop where
  bands : ∃ V : ℕ → Band K.G, J ≤ V m ∧
    ∀ j < m, (V (j+1)).span ≤ Real.log p ∧ Clean K σ (V (j+1)) ∧
      ∀ r g, (r,g) ∈ V (j+1) →
        ∀ e, |e| ≤ drift X →
          (r - Real.log (Real.exp e * weight X j / weight X (j+1)),g) ∈ V j ∧
          (r - Real.log (Real.exp e / weight X (j+1)),g) ∈ I

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
