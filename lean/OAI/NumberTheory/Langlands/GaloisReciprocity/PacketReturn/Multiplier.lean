module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Setup
import Mathlib.LinearAlgebra.Lagrange

/-!
# Spectral ratio multipliers

If the norm squared is constant on a progression, then
summing the Gram matrix against *any* weight depending
only on the frequency ratio gives the same result as
freezing the weight at ratio 1, by finite interpolation.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn


private lemma interpolate {ι : Type*} (s : Finset ι) (q : ι → Circle) (G : ι → ℂ) (c : ℂ)
    (h : ∀ n : ℕ, ∑ i ∈ s, (q i : ℂ) ^ n * G i = c)
    (f : Circle → ℂ) :
    ∑ i ∈ s, f (q i) * G i = f 1 * c := by
  classical
  let t := insert 1 (s.image q)
  let P := Lagrange.interpolate t (fun w : Circle => (w : ℂ)) f
  have hP (w) (hw : w ∈ t) : P.eval (w : ℂ) = f w :=
    Lagrange.eval_interpolate_at_node f Circle.coe_injective.injOn hw
  calc
    _ = ∑ i ∈ s, P.eval (q i : ℂ) * G i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hP _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))]
    _ = P.eval 1 * c := by
      simp_rw [eval_eq_sum, sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, h, one_pow, one_mul]
    _ = _ := by rw [← hP 1 (Finset.mem_insert_self ..), Circle.coe_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def Flat (s : Finset Circle) (A : Circle → V) (c : ℝ) : Prop :=
  ∀ n : ℤ, ‖∑ w ∈ s, (w : ℂ) ^ n • A w‖ ^ 2 = c

variable {s : Finset Circle} {A : Circle → V} {c : ℝ}

private lemma self_sq (x : V) : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K x

lemma Flat.multiplier (H : Flat s A c) (f : Circle → ℂ) :
    ∑ u ∈ s, ∑ w ∈ s, f (w / u) * ⟪A u, A w⟫_ℂ = f 1 * c := by
  rw [← Finset.sum_product']
  refine interpolate (s ×ˢ s) (fun p => p.2 / p.1) (fun p => ⟪A p.1, A p.2⟫_ℂ) _ ?_ _
  intro n
  have h := H (n : ℤ)
  simp only [zpow_natCast] at h
  rw [← h, Complex.ofReal_pow, ← self_sq, Finset.sum_product, sum_inner]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [inner_smul_right, inner_smul_left, map_pow, div_eq_mul_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj, mul_pow, mul_assoc]

lemma Flat.energy (H : Flat s A c) : ∑ u ∈ s, ‖A u‖ ^ 2 = c := by
  classical
  apply Complex.ofReal_injective
  let f : Circle → ℂ := fun r => if r = 1 then 1 else 0
  have hf : f 1 = 1 := ite_eq_left rfl
  rw [Complex.ofReal_sum, ← one_mul (c : ℂ), ← hf, ← H.multiplier]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_eq_single_of_mem u hu]
  · rw [div_self', hf, one_mul, Complex.ofReal_pow, self_sq]
  · intro w _ hne
    simp [f, div_eq_one, hne]

end OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn
