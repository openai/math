module

public import OAI.NumberTheory.Langlands.LatticeModifications.ShellWarp

/-!
# Two-speed warp

Perturbative arch motion in the normalized and unnormalized scales.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Traj Compression Period Real Digit EN ArithmeticIntersections.Meters
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι]

variable (ι) [DecidableEq ι]

def WarpSharp (B c : ℝ) : Prop :=
  ∀ {p : Nat.Primes} {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ}, Player P w →
  ∀ {M : Lab finiteKit} {z : Msg ι Unit M}, z.Valid →
  ∀ {r : ℝ}, r ∈ Set.Icc 0 1 → z.Focus B r →
  ∀ {e : ℝ}, e ∈ Set.Icc 0 1 →
  ∀ {T T' : Traj p ι}, StepOn T.M (slit p) → StepOn T'.M (slit p) →
  ∀ {t}, 0 ≤ t →
  ∀ {g}, T.See T' g t → ‖g.val - 1‖ ≤ c * min (e^16) (e^3*r) →
    dist (played P z T.Λ T.M t) (played P z T'.Λ T'.M t) ≤ e * t * √w

class WarpSharpAPI : Prop where
  warp (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℝ) :
    ∃ c > (0:ℝ), WarpSharp ι B c

end OAI.NumberTheory.Langlands.LatticeModifications
