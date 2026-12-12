module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Scale

/-! Basic thermal bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

variable {X I : Type}

lemma eu_mono [Fintype X] {x y : X → ℂ} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : eu x ≤ eu y := by
  rw [← sq_le_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]
  gcongr
  apply h

namespace Thermal
variable {t : ℝ} (P : Thermal t)
variable [Finite X] [Nonempty X] [Fintype I]
variable {L : Layout Plane X} {s : Finset Plane}

lemma sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {x : I → X → ℂ} {b} (h : ∀ i, P.ρ L (x i) ≤ b) :
    P.ρ L (∑ i, x i) ≤ (Fintype.card I : ℝ) ^ (width s + t) * b := by
  have hw := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg s) P.tpos
  rcases isEmpty_or_nonempty I with e|hne
  · simp [P.zero, Real.zero_rpow hw.ne']
  have hb := (P.nonneg ..).trans (h (Classical.choice hne))
  rw [← Real.rpow_le_rpow_iff (P.nonneg ..) (by positivity) (inv_pos.mpr hw),
      Real.mul_rpow (by positivity) hb, Real.rpow_rpow_inv (by positivity) hw.ne']
  refine (P.sum hs hL x).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.rpow_le_rpow (P.nonneg ..) (h i) (inv_pos.mpr hw).le)

lemma log_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {x : I → X → ℂ} (hx : ∑ i, x i ≠ 0) {b} (h : ∀ i, x i ≠ 0 → P.log L (x i) ≤ b) :
    P.log L (∑ i, x i) ≤ (width s + t) * Real.log (Fintype.card I) + b := by
  rcases isEmpty_or_nonempty I with e|hne
  · simp at hx
  rw [← Real.exp_le_exp, P.exp_log L hx, Real.exp_add, mul_comm (width s + t),
      ← Real.rpow_def_of_pos (by positivity)]
  apply P.sum_le hs hL
  intro i
  by_cases hi : x i = 0
  · rw [hi, P.zero]; positivity
  · rw [← P.exp_log L hi, Real.exp_le_exp]
    exact h i hi

/-- Multiply entrywise by a mask; pay its TP price and sup norm. -/
lemma mask_tp {m : X → ℂ} {a b} (h : TP L m a) (hb : ∀ i, ‖m i‖ ≤ b) (x) :
    P.ρ L (fun i => m i * x i) ≤ 2 ^ a * b ^ t * P.ρ L x := by
  cases nonempty_fintype X
  rw [show (fun i => m i * x i) = Matrix.diagonal m *ᵥ x by ext; simp [Matrix.mulVec_diagonal]]
  refine P.kernel ?_ (Op.diagonal m ((norm_nonneg _).trans (hb (Classical.arbitrary X))) hb) x
  have p := Layout.pure_eq (K := ℂ) (L.local_fst L) (L.local_snd L)
  rw [← add_zero a]
  apply ((h.pull (L.local_fst L)).mul p.tp).congr
  simp [vec, Matrix.diagonal_apply]

lemma mask_bound {m : X → ℂ} {b} (hm : L.Pure m) (hb : ∀ i, ‖m i‖ ≤ b) (x) :
    P.ρ L (fun i => m i * x i) ≤ b ^ t * P.ρ L x := by
  simpa using P.mask_tp hm.tp hb x

lemma mask {m : X → ℂ} (hm : L.Pure m) (hb : ∀ i, ‖m i‖ ≤ 1) (x) :
    P.ρ L (fun i => m i * x i) ≤ P.ρ L x := by
  simpa using P.mask_bound hm hb x

end Thermal

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
