module

public import OAI.NumberTheory.Langlands.Tensor.SoftContinuity
import Mathlib.Analysis.MeanInequalities

/-! # Products and convexity -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {ι : Type*}

theorem mass_sum (w : ℝ) (s : Finset ι) (f : ι → WithBot ℝ) :
    mass w (∑ i ∈ s, f i) = ∏ i ∈ s, mass w (f i) := by
  simp only [mass, coe_mul_sum, wexp_sum]

theorem soft_pi [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    {w : ℝ} (hw : 0 ≤ w) (f : ∀ i, κ i → WithBot ℝ) :
    soft w (fun p : ∀ i, κ i => ∑ i, f i (p i)) = ∑ i, soft w (f i) := by
  have h : IsClosed {v | soft v (fun p : ∀ i, κ i => ∑ i, f i (p i)) = ∑ i, soft v (f i)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hp := (h.closure_subset_iff (s := Set.Ioi 0)).mpr
  rw [closure_Ioi] at hp
  refine hp ?_ hw
  classical
  let := fun i => Fintype.ofFinite (κ i)
  intro v (hv : 0 < v)
  apply (strictMono_mass hv).injective
  simp only [mass_sum, mass_soft hv, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum]

variable [Finite ι] {w v : ℝ}

/-- Convexity and positive homogeneity, additive form. -/
theorem soft_subadd (hw : 0 ≤ w) (hv : 0 ≤ v) (f g : ι → WithBot ℝ) :
    soft (w+v) (fun i => f i + g i) ≤ soft w f + soft v g := by
  rcases lt_or_ge 0 (w+v) with h | h
  swap
  · exact (soft_le_nonpos h).mpr fun _ => add_le_add (le_soft ..) (le_soft ..)
  let := Fintype.ofFinite ι
  let a := w / (w+v)
  let b := v / (w+v)
  have ha : 0 ≤ a := div_nonneg hw h.le
  have hb : 0 ≤ b := div_nonneg hv h.le
  have hab : a+b = 1 := by unfold a b; rw [← add_div, div_self h.ne']
  obtain ⟨r,hr,hr',hf⟩ := soft_exists_credit hw f
  obtain ⟨s,hs,hs',hg⟩ := soft_exists_credit hv g
  apply soft_le_credit h.le (fun i => r i ^ a * s i ^ b)
  · intro i
    exact mul_nonneg (Real.rpow_nonneg (hr i) _) (Real.rpow_nonneg (hs i) _)
  · rw [finsum_eq_sum_of_fintype] at hr' hs' ⊢
    refine (Finset.sum_le_sum (fun i _ =>
      Real.geom_mean_le_arith_mean2_weighted ha hb (hr i) (hs i) hab)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact (add_le_add (mul_le_of_le_one_right ha hr') (mul_le_of_le_one_right hb hs')).trans
      hab.le
  · intro i
    rw [wlog_mul (Real.rpow_nonneg (hr i) _) (Real.rpow_nonneg (hs i) _),
      wlog_rpow (hr i), wlog_rpow (hs i), coe_mul_add]
    rw [← mul_assoc, ← WithBot.coe_mul, show (w+v)*a = w from mul_div_cancel₀ w h.ne',
      ← mul_assoc, ← WithBot.coe_mul, show (w+v)*b = v from mul_div_cancel₀ v h.ne',
      add_add_add_comm]
    exact add_le_add (hf i) (hg i)

end OAI.NumberTheory.Langlands.Tensor
