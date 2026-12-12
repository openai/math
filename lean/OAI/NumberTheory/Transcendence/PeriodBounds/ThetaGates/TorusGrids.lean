module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ShiftedGrids

/-!
# Grids on the torus

Backs also the literal labels (spacings h mod n*h) and
closest-point interpretation for *Arithmetic estimates* §F9, *p-adic Schanuel* θ-matrix.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

class TorusGridLaws : Prop extends Grids where
  /-- Coordinate labels with spacing h, period q. -/
  labels (n : ℕ) [NeZero n] {h q : ℝ} (hh : h ≠ 0) (hq : h * n = q) :
    (∀ a : Plane (ZMod n), ∃ z, digit a = inc z ∧ red n z = a) ∧
    ∀ u a, red n u = a ↔ ∃ v, h • inc u = h • digit a + q • inc v
  red_add (n u v) : red n (u+v) = red n u + red n v
  motion (γ : SL(2,ℤ)) (n) (u) :
    LPerm _ γ (red n u) = red n (PeriodBounds.motion γ *ᵥ u) ∧
    LPerm _ γ (inc u) = inc (PeriodBounds.motion γ *ᵥ u)
  base_shift (l : Level) :
    l.shift base false = l.N/3 ∧ l.shift base true = 0

  closest (v) (c : ℝ) (hc : 0 < c) :
    IsLeast (range fun z => dist v (c⁻¹ • inc z)) (gap (c • v) / c)
  gap_bounds (v) :
    gap v ∈ Icc 0 (1/2) ∧ (0 < gap v ↔ v ∉ range inc)
  scale_shift (n : ℕ) (v w u) (hw : w = v + inc u) :
    ∃ z, (n:ℝ) • w = (n:ℝ) • v + inc z

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
