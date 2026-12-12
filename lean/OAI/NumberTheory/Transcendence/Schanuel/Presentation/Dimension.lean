module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Small generator dimension accounting
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {X Y : Type}

theorem Surj.dim_bound [Fintype X] [Fintype Y] {M : Matrix Y X ℂ} (h : Surj M) :
    Fintype.card Y ≤ Fintype.card X := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (show Surjective M.mulVecLin from h)

theorem Gen.finite_rows (g : Gen Y) : Finite Y := by
  by_contra! hn
  let i := (Fin.valEmbedding (n := (Fintype.card g.portLayout.port).succ)).trans
    (Infinite.natEmbedding Y)
  simpa using (g.surj.rows i.injective).dim_bound

theorem Gen.Small.ncard {g : Gen X} {a d : ℝ} (s : Small g a d) :
    (Nat.card X : ℝ) ≤ d := by
  induction s with
  | mono _ _ h ih => exact ih.trans h
  | wire | pulse => rw [Nat.card_eq_fintype_card]
  | void => simp
  | @push X Y _ g _ _ _ M h ih =>
    have := (g.push M h).finite_rows
    let := Fintype.ofFinite Y
    refine le_trans ?_ ih
    simp only [Nat.card_eq_fintype_card]
    exact_mod_cast h.dim_bound
  | @rows X Y g _ _ _ f hf ih =>
    have := g.finite_rows
    exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans ih
  | prod s t hs ht =>
    rw [Nat.card_prod, Nat.cast_mul]
    exact mul_le_mul hs ht (Nat.cast_nonneg _) s.size_nonneg
  | @sigma I _ _ X g _ _ _ _ _ ih =>
    have := fun i => (g i).finite_rows
    rw [Nat.card_sigma, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => ih i

theorem Gen.Small.card [Fintype X] {g : Gen X} {a d : ℝ} (s : Small g a d) :
    (Fintype.card X : ℝ) ≤ d := by
  rw [← Nat.card_eq_fintype_card]
  exact s.ncard
