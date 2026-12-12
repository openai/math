module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Speed

/-!
# Shears with auxiliary node: comparator extension

Extension of some clauses of `Speed`; no Maxwell requirement on
comparator inputs here. Cf. `Router`, `Race` (results already available
in part; here the extension we want listed for comparison).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter
open scoped Topology ENNReal

variable [Digit] {A : Arena} {t : Therm}
local notation "N" => ComplexState A t Unit

def BundleBound (s : Set N) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ a ∈ s, ∀ b ∈ s, ShearBound a b B

structure AuxiliaryShearBounds : Prop where
  move_out (a b c : N) (z : ℂ) :
    MinSum (move a c z) (move b c z) (move (a.highOut b) c z) (move (a.lowOut b) c z)
  move_in (a b c : N) (z : ℂ) :
    MinSum (move c a z) (move c b z) (move c (a.lowOut b) z) (move c (a.highOut b) z)
  shear_out (a b c : N) (m : Bool) :
    Rules (loss m) (ShearBound a c) (ShearBound b c)
      (ShearBound (up m a b) c) (ShearBound (down m a b) c)
  shear_in (a b c : N) (m : Bool) :
    Rules (loss m) (ShearBound c a) (ShearBound c b)
      (ShearBound c (down m a b)) (ShearBound c (up m a b))
  move_phase {a b : N} (h : a.Maxwell ∨ b.Maxwell) {z w : ℂ} (he : ‖z‖ = ‖w‖) :
    move a b z = move a b w
  neg (a b : N) (z : ℂ) : move a b (-z) = move a b z
  shear_limit {a b : N} (h : a.Maxwell ∨ b.Maxwell) : Tendsto
    (fun z => ENNReal.ofReal (move a b z / ‖z‖)) (𝓝[≠] 0) (𝓝 (shearSpeed a b))
  directional (a b : N) :
    ∃ σ : ℂ → ℝ≥0∞,
      (∀ z, Tendsto (fun t : ℝ => ENNReal.ofReal (move a b (t • z) / |t|))
        (𝓝[≠] 0) (𝓝 (σ z))) ∧
      ∀ B, ShearBound a b B ↔ 0 ≤ B ∧ ∀ z, σ z ≤ ENNReal.ofReal (B * ‖z‖)
  finite {s : Set N} {B : ℝ} (h : BundleBound s B) (n : ℕ) :
    BundleBound (rounds s n) (16^n * B)

def AuxiliaryShearLaws : Prop :=
  ∀ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, AuxiliaryShearBounds (A := A) (t := t)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
