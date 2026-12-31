module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Piece
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Expense of integrating passive winding pairs

A centered marker pays little against a family of ages through clipped
levels, integrated over the strike. Uniform even on arbitrarily long
intervals.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open _root_.MeasureTheory Set
open GaloisReciprocity.Winding

private theorem span (κ z x : ℝ) : |sel κ z x| ≤ 1 := by
  rw [sel, abs_of_nonneg (le_min (le_max_right ..) zero_le_one)]
  exact min_le_right ..

private theorem expense_one {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1) (l r x y : ℝ) :
    (∫ z in Ioc l r, (sel κ z 0 * y - sel κ z x * y) ∂volume) ≤ 1 + x^2 + 2*y^2 := by
  have nf (u : ℝ) : IntegrableOn (fun z => sel κ z u * y) (Ioc l r) volume := by
    have c : Continuous (fun z => sel κ z u * y) := by
      unfold sel
      exact ((((continuous_const.sub continuous_id').div_const κ).max
        continuous_const).min continuous_const).mul continuous_const
    exact (c.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  let R := 1 + |x|
  have h : Integrable ((Icc (-R) R).indicator (fun _ => |y|)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have R0 : -R ≤ R := by dsimp only [R]; linarith [abs_nonneg x]
  refine le_trans (integral_mono ((nf 0).sub (nf x)) h.integrableOn ?_) ?_
  · intro z
    change sel κ z 0 * y - sel κ z x * y ≤ _
    by_cases hz : z ∈ Icc (-R) R
    · rw [indicator_of_mem hz, ← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have c (t : ℝ) : sel κ z t ∈ Icc 0 1 :=
        ⟨le_min (le_max_right ..) zero_le_one, min_le_right ..⟩
      have : |sel κ z 0 - sel κ z x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(c 0).1, (c 0).2, (c x).1, (c x).2]
      exact mul_le_of_le_one_left (abs_nonneg _) this
    rw [indicator_of_notMem hz]
    have : sel κ z 0 = sel κ z x := by
      rcases lt_or_ge z (-R) with hlt|hle
      · apply Eq.trans (b := 1)
        · apply min_eq_right; apply le_max_of_le_left
          rw [le_div_iff₀ hκ]; dsimp only [R] at hlt; linarith [abs_nonneg x]
        · symm; apply min_eq_right; apply le_max_of_le_left
          rw [le_div_iff₀ hκ]; dsimp only [R] at hlt; linarith [neg_abs_le x]
      · have : 1 + |x| < z := lt_of_not_ge fun he => hz ⟨hle, he⟩
        unfold sel
        rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg
          (by linarith [abs_nonneg x]) hκ.le), max_eq_right
          (div_nonpos_of_nonpos_of_nonneg (by linarith [le_abs_self x]) hκ.le)]
    rw [this, sub_self]
  · refine (setIntegral_le_integral h (.of_forall fun z =>
      indicator_nonneg (fun _ _ => abs_nonneg y) _)).trans ?_
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      smul_eq_mul, max_eq_left (sub_nonneg.mpr R0)]
    dsimp only [R]
    nlinarith [sq_nonneg (|x|-|y|), sq_nonneg (|y|-1), sq_abs x, sq_abs y]


variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem expense (x y : Score L) (hx : x.L2) (hy : y.L2) (h0 : y.mean = 0)
    {κ a : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1) (ha : 0 ≤ a)
    (l r : ℝ) (m : ℝ → Score L)
    (hf : ∀ z, Monotone (fun t => a * sel κ z t))
    (hm : ∀ z, m z = x.map (fun t => a * sel κ z t) (hf z)) :
    IntegrableOn (fun z => -(m z).pair y) (Ioc l r) volume ∧
      (∫ z in Ioc l r, -(m z).pair y) ≤ a * (rk (⊤ : L) + x.pair x + 2*y.pair y) := by
  let μ := (x.pairGrid y).law
  let ν := volume.restrict (Ioc l r)
  let f (z : ℝ) (p : ℝ × ℝ) := sel κ z 0 * p.2 - sel κ z p.1 * p.2
  have rx := x.realizes_fst y
  have ry := x.realizes_snd y
  have iy := ry.integrable hy.l1
  have ifn : Integrable (Function.uncurry f) (ν.prod μ) := by
    have iw := iy.comp_snd ν
    apply Integrable.sub
    · exact iw.bdd_mul (by unfold sel; fun_prop)
        (.of_forall fun p => by rw [Real.norm_eq_abs]; exact span ..)
    · exact iw.bdd_mul (by unfold sel; fun_prop)
        (.of_forall fun p => by rw [Real.norm_eq_abs]; exact span ..)
  have e : (fun z => -(m z).pair y) = fun z => a * ∫ p, f z p ∂μ := by
    funext z
    rw [hm z, (rx.map _ (hf z)).pair ry]
    have iy' : Integrable (fun p => sel κ z p.1 * p.2) μ :=
      iy.bdd_mul (by unfold sel; fun_prop)
        (.of_forall fun p => by rw [Real.norm_eq_abs]; exact span ..)
    unfold f
    rw [integral_sub (iy.const_mul _) iy', integral_const_mul, ← ry.mean, h0]
    simp only [mul_assoc, integral_const_mul, mul_zero, zero_sub, mul_neg]
  rw [e]
  refine ⟨ifn.integral_prod_left.const_mul a, ?_⟩
  rw [integral_const_mul, integral_integral_swap ifn]
  apply mul_le_mul_of_nonneg_left _ ha
  have i₁ := rx.integrable_sq hx
  have i₂ := ry.integrable_sq hy
  apply le_trans (integral_mono ifn.integral_prod_right
    (((integrable_const 1).add i₁).add (i₂.const_mul 2))
    (fun p => expense_one hκ hκ' l r p.1 p.2))
  simp only [Pi.add_apply]
  have i : Integrable (fun p => 1 + p.1 ^ 2) μ := (integrable_const 1).add i₁
  rw [integral_add i (i₂.const_mul 2),
      integral_add (integrable_const 1) i₁, integral_const, integral_const_mul,
      Grid.total, smul_eq_mul, mul_one, rx.pair rx, ry.pair ry]
  simp [μ, sq]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
