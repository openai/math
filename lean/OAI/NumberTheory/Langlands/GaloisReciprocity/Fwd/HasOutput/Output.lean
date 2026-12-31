module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Cheap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Output of sector extraction

Feeds the pose argument.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}

/-- Exact finite-dimensional marker output. -/
def HasOutput (P : PrimePlaces R) (s : Signal) : Prop :=
  ∃ (d : ℕ) (M : Set (EuclideanSpace ℂ (Fin d))) (σ : Measure M)
    (L : ℝ) (q : Probe L) (T : ℕ → SlotTape R L M),
    IsCompact M ∧
    (∀ x ∈ M, ‖x‖ = 1) ∧ Submodule.span ℂ M = ⊤ ∧
    σ.support = Set.univ ∧
    (σ.prod σ).map (fun xy => inner ℂ xy.1.val xy.2.val) = s.μ ∧
    SlotTower P s.good T σ ∧ q.Valid ∧ (∀ n, (T n).Cheap σ q) ∧
    ∀ n p j B C r, (T n).Reads s.good p j B C r →
      ∀ᵐ xy ∂((T n).lensPair P p r B C).law,
        inner ℂ xy.1.val xy.2.val = s.rho p j

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
