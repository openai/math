module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Forms

/-!
# Two flags and plans

Linear algebra for *Arithmetic estimates* B6. The cost geometry works also for
non-field charts; this is the literal case in the text.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

namespace Forms

variable {K : Type} [Field K] {n : ℕ}

/-- How temperatures can pair on two lines. Here i is the
index of the lowest bottom temperature, j the index of the
highest top temperature. -/
def Pairs (B T : Forms K 2) (p : Pos 2) (E : Forms K 2) (q : Pos 2) : Prop :=
  ∃ b t : Equiv.Perm (Fin 2), (∀ i, q.1 (b i) = p.1 i) ∧ (∀ j, q.2 (t j) = p.2 j) ∧
  ∀ (i j : Fin 2), (∀ r ≠ i, p.1 i < p.1 r) → (∀ r ≠ j, p.2 r < p.2 j) →
    K ∙ E (b i) = K ∙ B i ∧ K ∙ E (t j) = K ∙ T j ∧
    (K ∙ B i = K ∙ T j ↔ b i = t j) ∧
    (K ∙ B i ≠ K ∙ T j → ∀ r ≠ i, b r = t j)

/-- Witnessed graded lifting, for top flag. Even on every
adaptation.

* Second clause: coordinate characterization at a top level a.
  In its graded piece, the given labeled vectors form a basis:
  writing a sum over exactly the cutoff indices (using zero off
  them), equality with x mod higher levels is precisely agreement
  of these coefficients, which can also be set by the displayed
  formula.
* Last clause: the coordinates are adapted even to the bottom flag
  induced there (using actual lifts in the first clause).
-/
def Graded (U L : ℝ → Submodule K (Fin n → K))
    (E : Forms K n) (q : Pos n) : Prop :=
  (∀ i, E i ∈ U (q.2 i) ⊓ L (q.1 i)) ∧
  (∀ a x, x ∈ U a →
    ∀ c : Fin n → K, (∀ i, q.2 i ≠ a → c i = 0) →
      ((x - ∑ i, c i • E i) ∈ (⨆ r > a, U r : Submodule K (Fin n → K)) ↔
        ∀ i, q.2 i = a → c i = E.repr x i)) ∧
  (∀ b x, x ∈ L b → ∀ i, b < q.1 i → E.repr x i = 0)

end Forms

open Forms

structure FlagTemplates : Prop where
  both {K : Type} [Field K] {n : ℕ} (B T : Forms K n) (p : Pos n) :
    ∃ E q, Adapt B T p E q
  graded {K : Type} [Field K] {n : ℕ} (B T E : Forms K n) (p q : Pos n) :
    Adapt B T p E q → Graded (top T p.2) (bot B p.1) E q
  fit {K : Type} [Field K] {n : ℕ}
    (X : Type) [AddCommGroup X] [Module K X]
    (B T E : Forms K n) (p q : Pos n) :
    Adapt B T p E q →
    ∃ w, (chart X B T).Fits p w ∧ w.E = E.readout ∧ w.pos p = q
  clear {K : Type} [Field K] {n : ℕ}
    (X : Type) [AddCommGroup X] [Module K X] (B T : Forms K n) :
    (chart X B T).Clear
  match_two {K : Type} [Field K] (B T E : Forms K 2) (p q : Pos 2) :
    Adapt B T p E q → Pairs B T p E q
  changes (K : Type) [Field K] :
    ∃ B T : Forms K 2, K ∙ B 1 = K ∙ T 1 ∧ ∀ j, K ∙ B 0 ≠ K ∙ T j
  set_orders :
    ∃ lo hi : Fin 2 → Fin 2 → ℝ,
      (∀ i r : Fin 2, r ≠ i → lo i i < lo i r ∧ hi i r < hi i i) ∧
      (∀ j : Fin 2, lo 0 j = lo 1 (1-j) ∧ hi 0 j = hi 1 (1-j))

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
