module

public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Action
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Swap
import OAI.NumberTheory.Transcendence.Schanuel.Growth.SquaredDistance

/-!
# Pairing under a linear action

Finite shear bounds in both directions control the distance between
representatives after a change of coordinates.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Matrix Filter

theorem Microstates.RepDistance.of_estimates : RepDistance where
  close ha := ((LimitState.represents _).sq_eq ha).trans (LimitState.sq_self _)

namespace FullRegister

variable [StateSpace.Facts] {ι α β : Type} [Fintype α] [Fintype β] {M : DigitScale ι}

/-- Finite-width macro estimate, one-way. -/
def SmallShear (g : ι → Matrix β α ℂ) (x : FullRegister M α) (y : FullRegister M β) : Prop :=
  ∀ n : ι → ℕ, M.N ≤ n →
    M.toScale.Negligible fun i => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) (n i)) ((M.microstates i).grow (x.rep i) (n i))

variable [Microstates.Ready] [Microstates.GLAction] [DecidableEq α] [DecidableEq β]
variable {g : ι → Matrix β α ℂ} {h : ι → Matrix α β ℂ}
variable {x : FullRegister M α} {y : FullRegister M β} {z : M.Micro α} {w : M.Micro β}

theorem SmallShear.negligible_shearDist (hh : SmallShear g x y) (hx : Pairs x z) (hy : Pairs y w) :
    M.toScale.Negligible fun i => (M.microstates i).shearDist (g i) (z i) (w i) := by
  obtain ⟨b, hb, h⟩ := Scale.negligible_uniform (.of_forall M.weight_pos)
    (fun i (n : Set.Ici (M.N i)) => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) n) ((M.microstates i).grow (x.rep i) n))
    (fun n => hh (fun i => (n i).val) (fun i => (n i).2))
  apply (hb.add ((hx.negligible.add hy.negligible).const_mul 2)).mono (fun i => Microstates.shearDist_nonneg ..)
  filter_upwards [h] with i hi
  apply (M.microstates i).shearDist_le (a := x.rep i) (b := y.rep i)
  filter_upwards [Microstates.eventually_large (M.N i)] with n hn
  exact (le_abs_self _).trans (hi ⟨n, hn⟩)

/-- Send a partner through GL, using two-way finite shear estimates. -/
theorem Pairs.of_smallShear [Microstates.RepDistance] (hx : Pairs x z)
    (hy : LimitState.Band 0 1 y)
    (he : InversePair (matrixGerm M.U g) (matrixGerm M.U h))
    (hf : SmallShear g x y) (hb : SmallShear h y x) :
    Pairs y (fun i => (M.microstates i).gl (g i) (z i)) := by
  obtain ⟨w, hw⟩ := exists_pairs hy
  apply hw.of_negligible
  apply Scale.Negligible.symm
  apply (((hf.negligible_shearDist hx hw).const_mul 2).add (hb.negligible_shearDist hw hx)).bound_dist
  have r := he.right
  have l := he.left
  rw [← matrixGerm_mul, ← matrixGerm_one, matrixGerm_eq] at r l
  filter_upwards [r, l] with i ri li
  exact Microstates.dist_gl_le_shearDist _ ⟨ri, li⟩ _ _

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
