module

public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI

/-!
# Small arch changes of the experiment

Fixed scalar blur. Control is linear in resolution and polynomial in requested error.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Traj Compression Period Real Digit EN ArithmeticIntersections.Meters
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι]

namespace Compression.Msg

/-- First-moment bandwidth constraint, stated at resolution r. -/
def Focus {M : Lab finiteKit} (z : Msg ι Unit M) (B r : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ (z.σ = fun _ ↦ σ) ∧
    r * (FinLaw.unif M).expect (fun i ↦ ‖(z.m i).1‖) ≤ B * σ

lemma Focus.mono {M : Lab finiteKit} {z : Msg ι Unit M} {B B' r : ℝ} (h : z.Focus B r)
    (hb : B ≤ B') : z.Focus B' r := by
  obtain ⟨σ, hs, he, hm⟩ := h
  exact ⟨_, hs, he, hm.trans (mul_le_mul_of_nonneg_right hb hs.le)⟩

end Compression.Msg

variable (ι) [DecidableEq ι]

def Warp (B c : ℝ) : Prop :=
  ∀ {p : Nat.Primes} {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ}, Player P w →
  ∀ {M : Lab finiteKit} {z : Msg ι Unit M}, z.Valid →
  ∀ {r : ℝ}, r ∈ Set.Icc 0 1 → z.Focus B r →
  ∀ {e : ℝ}, e ∈ Set.Icc 0 1 →
  ∀ {T T' : Traj p ι}, StepOn T.M (slit p) → StepOn T'.M (slit p) →
  ∀ {t}, 0 ≤ t →
  ∀ {g}, T.See T' g t → ‖g.val - 1‖ ≤ c * e^16 * r →
    dist (played P z T.Λ T.M t) (played P z T'.Λ T'.M t) ≤ e * t * √w

theorem Warp.mono {B c c' : ℝ} (h : Warp ι B c) (hc : c' ≤ c) : Warp ι B c' := by
  intro _ _ _ _ hP _ _ hz _ hr hf _ he _ _ hx hy _ ht _ hs hg
  exact h hP hz hr hf he hx hy ht hs (hg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) hr.1))

class WarpAPI : Prop where
  warp (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℝ) :
    ∃ c > (0:ℝ), Warp ι B c

end OAI.NumberTheory.Langlands.LatticeModifications
