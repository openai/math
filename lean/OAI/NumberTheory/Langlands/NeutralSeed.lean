module

public import OAI.NumberTheory.Langlands.FlagSeparation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Separation of flags (P4 neutral:seed)

This file states the assumption using **real** scores (on a finite
flag). Follows the original quantification including unimodularity and
the precise Kraft hypothesis. See `NeutralSeed.NeutralSeedBound` for the arrow from
this to our working seed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Real

variable {C : Ac} [Abel C]

namespace NFlag

/-- The flag is presented by a chain of cuts indexed from 0 through n,
with nondecreasing real scores w. An arrow has loss ≤ c if
it respects all the corresponding score superlevel inclusions,
equivalently the condition here: whenever wᵢ - c > wⱼ the i-th
cut goes inside cut j+1. -/
def RealLoss {X : C} {n : ℕ} (F : NFlag n (Sb X)) (w : ℕ → ℝ) (f : Mor X X) (c : ℝ) : Prop :=
  ∀ i, i ≤ n → ∀ j, j ≤ n → w j + c < w i → f.Sends (F.ge i) (F.ge (j+1))

variable {P : C} {I : Type*} [Finite I] {n : ℕ}

/-- Switching RMS for scores w. -/
def realSwitch [Measured C] (F : NFlag n (Sb (copies I P))) (w : ℕ → ℝ) : ℝ :=
  √((F.replicate I).eval F.other (fun i j => (w i - w j)^2) / len C (copies (I × I) P))

end NFlag

/-- The property required in neutral:seed for fixed constants (intended
for c > 0 and a positive d₀). -/
def NeutralSeed (C : Ac) [Abel C] [Measured C] [QLinear C] (c : ℝ) (d₀ : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I], d₀ ≤ Fintype.card I →
  ∀ (J : Type) [Fintype J] (g : J → MatIso I I), (∀ j, (g j).Unimod) →
    ∀ a : J → ℝ, (∀ j, 1 ≤ a j) → (∑ j, exp (- a j)) < 1 / 2 →
      ∃ P : C, 0 < len C P ∧
        ∃ (n : ℕ) (F : NFlag n (Sb (copies I P))) (w : ℕ → ℝ),
          Monotone w ∧
          (∀ i, i ≤ n → |w i| ≤ c⁻¹ * √(log (Fintype.card I))) ∧
          (∀ j, F.RealLoss w (bipro.scalar P (g j).mat) (c⁻¹ * a j)) ∧
          c * √(log (Fintype.card I)) ≤ F.realSwitch w

namespace NFlag

variable {X : C} {n : ℕ}

theorem realLoss_cast {F : NFlag n (Sb X)} {f : Mor X X} {k : ℕ} {c : ℝ}
    (h : Loss f F F k) (hc : k ≤ c) :
    F.RealLoss (fun i => i) f c := by
  intro i _ j _ hij
  change (j:ℝ) + c < i at hij
  have hh : j + k < i := by exact_mod_cast ((add_le_add le_rfl hc).trans_lt hij)
  have hf := Mor.sends_iff_push.mp (h (j+1))
  exact Mor.sends_iff_push.mpr ((f.push_mono (F.anti (by omega))).trans hf)

theorem realSwitch_cast [Measured C] {I : Type*} [Finite I] (F : NFlag n (Sb (copies I X))) :
    F.realSwitch (fun i => i) = F.switchRms := by
  rw [realSwitch, eval_sq_sub, ← switchCost, ← switchRms_sq, sqrt_sq F.switchRms_nonneg]

end NFlag
end OAI.NumberTheory.Langlands
