module

public import OAI.NumberTheory.ShaAV.AG.CI.Lower
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.AG.CI.Regularity
import OAI.NumberTheory.ShaAV.AG.CI.Upper
import OAI.NumberTheory.ShaAV.NN.Tendsto
import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting transverse intersections via Hilbert asymptotics
-/

namespace SAV.CI

open Filter
open scoped Topology

private lemma tendsto_multichoose (g : ℕ) :
    Tendsto (fun n : ℕ => (g.multichoose n : ℝ) / (n : ℝ)^g) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (NN.tendsto_shift_choose (1+g) 1 g).sub (NN.tendsto_shift_choose g 1 g)
  rw [sub_self] at h
  refine h.congr fun n => ?_
  rw [← sub_div, ← add_assoc]
  congr 1
  rw [sub_eq_iff_eq_add', ← Nat.cast_add]
  congr 1
  rw [← Nat.sum_range_multichoose, ← Nat.sum_range_multichoose, Finset.sum_range_succ]

private lemma tendsto_between (g s a : ℕ) (h : ℕ → ℕ)
    (hl : ∀ n, s * (n+g).choose g ≤ h n)
    (hu : ∀ n, h n ≤ s * (n+g).choose g + a * g.multichoose n) :
    Tendsto (fun n : ℕ => (h n : ℝ) / (n : ℝ)^g)
      atTop (𝓝 ((s : ℝ) / g.factorial)) := by
  have l := (NN.tendsto_shift_choose g 0 g).const_mul (s : ℝ)
  simp only [add_zero, mul_one_div] at l
  have u := l.add ((tendsto_multichoose g).const_mul (a : ℝ))
  rw [mul_zero, add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun n => ?_) (fun n => ?_)
  · dsimp only
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hl n
  · dsimp only
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hu n

variable [NNData] [NNTheory] (X : AV) {d : ℕ}

private lemma tendsto_hilbert (hd : 0 < d) (M : ℕ) :
    Tendsto (fun n : ℕ => (Module.finrank ℂ (X.forms (M+n*d)) : ℝ) / (n : ℝ)^X.g)
      atTop (𝓝 ((X.e : ℝ) * d^X.g / X.g.factorial)) := by
  have h : Tendsto (fun n => n*d) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hd) tendsto_id
  rw [← div_mul_eq_mul_div]
  refine (((X.tendsto_hilbert_shift M 0).comp h).mul_const _).congr fun n => ?_
  simp only [Function.comp_apply, add_zero]
  rw [add_comm M, Nat.cast_mul, mul_pow, ← div_div, div_mul_cancel₀ _ (by positivity)]

public lemma count [SmoothKit]
    (harc : ∀ x : X, ∃ ξ : X.Arc (Fin X.g), ξ.base = x ∧ LinearIndependent ℂ ξ.velocity)
    {f : Fin X.g → X → ℂ} (hd : 0 < d) (hf : ∀ i, f i ∈ X.forms d)
    (ht : X.Transverse d f) :
    (zeros f).ncard = X.e * d^X.g := by
  choose ξ hb hv using fun x : zeros f => harc x
  obtain ⟨r, -, hr⟩ := exists_bound X.toPV
  let M := r*d
  have hM (n) : Interp X.toPV d f (M+n*d) := hr hd hf ht (Nat.le_add_right M _)
  have h := tendsto_nhds_unique
    (tendsto_between X.g (zeros f).ncard _ _ (lower hf ht hM ξ hb hv) (upper hM))
    (tendsto_hilbert X hd M)
  rw [div_left_inj' (by exact_mod_cast (Nat.factorial_pos X.g).ne')] at h
  exact_mod_cast h

end SAV.CI
