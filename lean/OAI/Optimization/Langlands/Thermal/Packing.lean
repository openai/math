module

public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Thermal packing statement (for P2)

All ranks in the statement are normalized to have total one.
Probe legs G are indexed by the root (none) and N ends (some i).
Test repeated words via arbitrary independent-product embeddings in a
tower (only one order needed), with arbitrarily small coefficients.
-/

@[expose] public section

noncomputable section

open MeasureTheory

universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
variable {N : ℕ} {M : ℕ → Type u} [∀ n, CompleteLattice (M n)] [∀ n, Ranked (M n)]
  [∀ n, CutOK (M n)]

/-- Weighted word. Head of list is latest. -/
def word (step : ∀ n, IndepPair (M n) L (M (n+1))) (G : Score L) :
    (w : List ℝ) → Score (M w.length)
  | [] => 0
  | t :: w => (step w.length).tensor (word step G w) (G.scale t)

def clock (w : List ℝ) : ℝ := (w.map (· ^ 2)).sum

/-- Exponential cost of moving from X to Y. -/
def action (X Y : Score L) : ℝ := ∫ p, Real.exp (p.2 - p.1) ∂(X.pairLaw Y)

def roof [NeZero N] (X : Option (Fin N) → Score L) : Score L :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => X (some i))

def tol (P : ℕ) : ℝ := 1 / (P : ℝ) ^ 1000

def horizon (P : ℕ) : ℝ := (P : ℝ) ^ 1010

structure Test (P : ℕ) [NeZero N] (G : Option (Fin N) → Score L)
    (step : ∀ n, IndepPair (M n) L (M (n+1))) : Prop where
  norm : rk (⊤ : L) = 1
  norm_zero : rk (⊤ : M 0) = 1
  bounded : ∀ i, (G i).Bounded
  centered : ∀ i, (G i).mean = 0
  small : ∀ i, (G i).d2 0 ≤ P
  lower : ∀ i, 1 - tol P ≤ (G none).d2 (G (some i)) ^ 2
  upper : ∀ i, (G none).d2 (G (some i)) ^ 2 ≤ 4
  heat : ∃ η > (0:ℝ), ∀ w : List ℝ, (∀ t ∈ w, t ∈ Set.Icc 0 η) → clock w ≤ horizon P →
    action (word step (G none) w) (roof (fun i => word step (G i) w))
      ≤ Real.exp (clock w / 2 + P)

/-- Packing lemma (interface to be proved). -/
def Packing : Prop :=
  ∀ (P N : ℕ) [NeZero N], 10 ≤ P → N = 2 ^ (P ^ 40) →
  ∀ {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (G : Option (Fin N) → Score L)
    {M : ℕ → Type u} [∀ n, CompleteLattice (M n)] [∀ n, Ranked (M n)]
    [∀ n, CutOK (M n)] (step : ∀ n, IndepPair (M n) L (M (n+1))),
    Test P G step →
      ∃ i j, i ≠ j ∧ (G (some i)).d2 (G (some j)) ^ 2 ≤ 1 / (P : ℝ) ^ 8

end OAI.Optimization.Langlands.Thermal
