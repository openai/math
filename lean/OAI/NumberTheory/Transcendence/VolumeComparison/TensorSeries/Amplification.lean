module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
public import OAI.NumberTheory.Transcendence.VolumeComparison.Port

/-!
# Amplifying coefficients

Passage to powers for local growth and evaluation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Arith Puiseux MatrixApprox
open scoped Kronecker

variable {J K X Y : Type} [Fintype J] [Field K]
variable {I : Type} [Fintype I]

theorem Puiseux.quote_pi [DecidableEq I] [Fintype X] [Fintype Y]
    {e : J → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : J → ℝ}
    {m : J → ℤ} {b : ℝ} {T : I → Matrix X Y (Puiseux J K)}
    (g : ∀ i, Quote e v σ h m b (T i)) :
    Quote e v σ h (Fintype.card I • m) (Fintype.card I * b) (piKronecker T) := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
    · rw [← hn, Fintype.card_eq_zero, zero_smul, Nat.cast_zero, zero_mul]
      rw [show piKronecker T =
        (box (1 : Puiseux J K)).submatrix (fun _ => ()) (fun _ => ()) by
          ext; simp [piKronecker_apply, box]]
      exact bill_one.quote.submatrix (Function.injective_of_subsingleton _)
        (Function.injective_of_subsingleton _)
    have hh : n = 1 + Fintype.card {j // j ≠ i} := by
      simpa [hn] using Fintype.sum_eq_add_sum_subtype_ne (fun _ => (1:ℕ)) i
    rw [hh, add_smul, one_smul, Nat.cast_add, add_mul, Nat.cast_one, one_mul,
      piKronecker_split T i]
    exact ((g i).kron (ih _ (by omega) (fun _ => g _) rfl)).submatrix
      (Equiv.injective _) (Equiv.injective _)

theorem Port.evalM_pi {f : PeriodBounds.ValuationType} [CompleteSpace f.Top] (p : Port J K f)
    {T : I → Matrix X Y (Puiseux J K)} (h : ∀ i, AbsoluteM p.σ p.z (T i)) :
    p.evalM (piKronecker T) = piKronecker fun i => p.evalM (T i) := by
  ext x y
  simp only [piKronecker_apply, Port.evalM_apply, ← map_prod]
  let g (i) : absoluteRing p.σ p.z := ⟨_, h i (x i) (y i)⟩
  rw [show ∏ i, T i (x i) (y i) = (↑(∏ i, g i)) from
    (map_prod (absoluteRing p.σ p.z).subtype g _).symm]
  exact congrArg _ (map_prod (evalRingHom p.σ p.z) g _)

end OAI.NumberTheory.Transcendence.VolumeComparison
