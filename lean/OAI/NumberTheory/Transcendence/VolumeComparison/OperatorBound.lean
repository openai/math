module

public import OAI.NumberTheory.Transcendence.VolumeComparison.OperatorNorm
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator

/-!
Backup on the operator norm convention: characterization by vectors (finite), place invariance.
-/

public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Arith OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice Matrix
attribute [local instance] Arith.primes_fact

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem opNorm_sup (p : Nat.Primes) (M : Matrix X Y ℂ_[p.val]) (r : ℝ) :
    opNorm (some p) M ≤ r ↔ 0 ≤ r ∧ ∀ y, ‖M *ᵥ y‖ ≤ r * ‖y‖ := by
  classical
  change PadicSchanuel.LocalWeights.matrixMaxNorm M ≤ _ ↔ _
  rw [← PadicSchanuel.LocalWeights.entrywiseNormBound_iff]
  constructor
  · exact fun h => ⟨h.1, fun y => by simpa [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_eq_norm] using h.mulVec y⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun i j => by
      change ‖M i j‖ ≤ _
      simpa [Pi.norm_single] using (norm_le_pi_norm _ i).trans (h (Pi.single j 1))⟩

open NumberField InfinitePlace
open scoped ComplexConjugate

theorem opNorm_place {K : Type} [Field K] (M : Matrix X Y K)
    (v : Option Nat.Primes) {σ τ : K →+* completedAt v}
    (h : ∀ x, ‖σ x‖ = ‖τ x‖) :
    opNorm v (M.map σ) = opNorm v (M.map τ) := by
  classical
  suffices ∀ i j : K →+* completedAt v, (∀ x, ‖i x‖ = ‖j x‖) →
      opNorm v (M.map i) ≤ opNorm v (M.map j) from
    le_antisymm (this _ _ h) (this _ _ fun x => (h x).symm)
  intro i j e
  cases v with
  | none =>
    have he : mk j = mk i := by ext; exact (e _).symm
    rcases mk_eq_iff.mp he with rfl|rfl
    · exact le_rfl
    exact (op_iff ..).mp (Op.norm (M.map j)).conj_map
  | some p =>
    exact opNorm_some_le _ _ (by simp) (opNorm_nonneg ..) (fun x y =>
      (e _).trans_le (entry_le_opNorm _ (M.map j) x y))

end OAI.NumberTheory.Transcendence.VolumeComparison
