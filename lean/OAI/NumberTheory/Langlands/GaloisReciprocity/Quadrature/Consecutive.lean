module

import Mathlib.LinearAlgebra.Vandermonde
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Test
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Projection

/-!
# Consecutive windows

The dimension parameter specializes exactly, so the projection
test asks for q readings with q the manuscript number.
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


variable {n : ℕ} {I : Type} [Fintype I]

open scoped Classical

private theorem others (i : I) :
    Fintype.card {j // j ≠ i} = Fintype.card I - 1 :=
  (Fintype.card_subtype_compl (· = i)).trans (by rw [Fintype.card_subtype_eq])

theorem window_length {a : Blend (Fin n)} {u : I → Circle} (inj : Injective u) {i}
    (sel : Selects a.w consecutive u i) : Fintype.card I ≤ n := by
  by_contra! lt
  obtain ⟨e⟩ : Nonempty (Fin n ↪ {j // j ≠ i}) :=
    Function.Embedding.nonempty_of_card_le (by rw [others,Fintype.card_fin]; omega)
  have points : Injective (fun j => ((u (e j) / u i : Circle) : ℂ)) := by
    intro j k h
    exact e.injective (Subtype.ext (inj (div_left_inj.mp (Subtype.ext h))))
  have zero : (fun j => (a.w j : ℂ)) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero points
    intro j
    exact (pulse_window _ _).symm.trans (sel _ (e j).property)
  apply a.ne_zero
  funext j
  exact Complex.ofReal_eq_zero.mp (congrFun zero j)

namespace Probe

variable {s : Probe I n}

theorem independent (inj : Injective s.u) (step : s.shift = consecutive)
    (size : Fintype.card I ≤ n) :
    LinearIndependent ℂ (fun i => euclid (s.v i)) := by
  let e := Fintype.equivFin I
  suffices h : LinearIndependent ℂ (fun i => euclid (s.v (e.symm i))) by
    simpa [Function.comp_def] using h.comp e e.injective

  rw [Fintype.linearIndependent_iff]
  intro c eq
  suffices c = 0 by intro i; rw [this]; rfl
  have points : Injective (fun i => (s.u (e.symm i) : ℂ)⁻¹) :=
    fun _ _ h => e.symm.injective (inj (Subtype.ext (inv_injective h)))
  apply eq_zero_of_forall_pow_sum_mul_pow_eq_zero points
  intro j
  have coord := congrArg (EuclideanSpace.projₗ (j.castLE size)) eq
  rw [map_sum,map_zero] at coord
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans coord
  rw [map_smul]
  change _ = c i * (s.u (e.symm i) : ℂ) ^ (-s.shift (j.castLE size))
  rw [step,zpow_neg,consecutive,zpow_natCast,inv_pow]
  rfl

theorem consecutive_dimensions (inj : Injective s.u) (step : s.shift = consecutive)
    {a} (sel : s.Selected a) :
    s.t = Fintype.card I - 1 ∧ s.q = n - Fintype.card I + 1 := by
  rw [Selected,step] at sel
  have size := window_length inj sel
  have p : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨s.target⟩
  have t : s.t = Fintype.card I - 1 :=
    (finrank_span_eq_card ((independent inj step size).comp
      _ Subtype.val_injective)).trans (others s.target)
  exact ⟨t,by have := s.count; omega⟩

end Probe

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
