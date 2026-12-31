module

public import Mathlib.Data.ZMod.Basic
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.API
public import OAI.Combinatorics.Langlands.LogSize

/-!
# Combining rank motion with vertical matching

Finite incompatibility used for recurrence weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open Combinatorics.Langlands

open Real RankMotion

variable {n d : ℕ} {V : BandID n d → Type}
variable {k : ℕ} {Y : Type} [AddCommGroup Y]

/-- Translation by `t y` on a register of size k. Activate by parameter s
via conjugating by a shear (with additional register z). -/
def amount (t : Y → ZMod k) (s : Y) (w : ZMod k × Y) : ZMod k :=
  t (w.2 + w.1.val • s)

variable (t : Sigma V → Y → ZMod k)

/-- Activation changes any one translation by a small list. -/
def Mild (ε : ℝ) (s : Sigma V → Y) : Prop :=
  ∀ v, 1 + logSize (Set.range fun w => amount (t v) (s v) w - t v w.2) ≤ ε * log k

/-- Activated translations together encode z, modulo a small list. -/
def Audible {i : Fin n} (ε : ℝ) (s : Sigma V → Y) (v : ∀ j, V (i, j)) : Prop :=
  ∃ e : Equiv.Perm (ZMod k),
    1 + logSize (Set.range fun w =>
      (∑ j, amount (t (site v j)) (s (site v j)) w) - e w.1) ≤ ε * log k

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable [∀ b, Fintype (V b)]

/-- Echoing translations: starting parameters only mildly activate;
but they are close in rank to parameters audibly activating on a chosen row. -/
def Echo (c : Chart X V) (ε : ℝ)
    (run : ∀ i, (∀ j, V (i, j)) → Prop) : Prop :=
  ∃ μ : FinLaw (Sigma V → Y), (∀ s ∈ μ.support, Mild t ε s) ∧
    ∀ i, ∃ (ν : FinLaw (Sigma V → Y)) (η : ℝ), η ≤ ε ∧ Close η (blocks c) μ ν ∧
      ∀ s ∈ ν.support, ∀ v, run i v → Audible t ε s v

/-- Uniform incompatibility of echo and matching, when the number of rows
is large compared with the total bits in the three registers normalized by log k. -/
def EchoTheorem : Prop :=
  ∀ (n d : ℕ), ∃ ε > 0, ∀ (k : ℕ) (Y : Type) [AddCommGroup Y] [Finite Y],
    1 < k →
    log (Nat.card (ZMod k × ZMod k × Y)) ≤ (n / 2) * log k →
    ∃ req : Need, ∀ {C : Ac.{0}} [Abel C] [Measured C] {X : C}, req.Ok C →
      len C X = 1 →
      ∀ {V : BandID n d → Type} [∀ b, Fintype (V b)] (c : Chart X V) {run},
        Vertical ε c run → ∀ (t : Sigma V → Y → ZMod k), ¬ Echo t c ε run

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
