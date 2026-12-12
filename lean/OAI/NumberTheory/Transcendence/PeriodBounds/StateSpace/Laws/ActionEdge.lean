module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Further precision on E.5–6
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

open scoped Matrix.Norms.L2Operator

/-- Coordinate convention on paired wires (as Grid.real coordinates). -/
def coordinatePairing {ι : Type} : (ι → ℂ) ≃ (ι × Bool → ℝ) where
  toFun x i := if i.2 then (x i.1).im else (x i.1).re
  invFun y i := ⟨y (i,false), y (i,true)⟩
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_,b⟩ => by cases b <;> rfl

class ActionEdgeFacts : Prop where
  all_radii [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]
      (x : StateSpace A t ι) (hx : x.Localized)
      {g : Matrix ι ι ℝ} (hg : |g.det| = 1) (K : ℝ) :
    ∃ b : Bond, ∀ (n : ℕ) (p : Equiv.Perm (box ι n)), Implements K g p →
      dist (AmbientSpace.embed t (run p (x.rho n))) (x.act g).val ≤ b.fee n
  compact [Digit] {ι : Type} [Fintype ι] [DecidableEq ι]
      (w : ℝ) (a : Bond) {s : Set (Matrix ι ι ℝ)}
      (hg : ∀ g ∈ s, g.det ≠ 0) (c : IsCompact s) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ g ∈ s, (x.act g).Close b S
  moderate {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι 𝕜} (hg : g.det ≠ 0) {t : ℝ} (h : Real.log (max ‖g‖ ‖g⁻¹‖) ≤ t) :
    Moderate t g
  pair_mulVec {ι κ : Type} [Fintype ι] (g : Matrix κ ι ℂ) (x : ι → ℂ) :
    coordinatePairing (g.mulVec x) = (realify g).mulVec (coordinatePairing x)

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
