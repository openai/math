module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostBound
public import OAI.NumberTheory.Langlands.ERealDefs
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Accounting at normalized and unnormalized scales
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity

open _root_.MeasureTheory
open scoped ENNReal

def Reserve (H D : ℝ) (f : ℝ → EReal) : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    eIntegral (volume.restrict (Set.Ioc (-R) R)) f ≤ ↑(R * H + D)

def Expense (C : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    IntegrableOn g (Set.Ioc (-t) t) volume ∧
    (∫ z in Set.Ioc (-t) t, g z) ≤ C

theorem reserve_of_winding
    {H : ℝ≥0∞} {D C : ℝ} {h : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (bound : Winding.IntegralBound D H h)
    (expense : Expense C g) {s : ℝ} (pos : 0 < s)
    {f : ℝ → EReal} (le : ∀ z, f (s * z) ≤ h z + ↑(g z)) :
    Reserve H.toReal (s * (D+C)) f := by
  intro R hR
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ R = s * t :=
    ⟨R/s, div_nonneg hR pos.le, (mul_div_cancel₀ R pos.ne').symm⟩
  have st : -(s * t) ≤ s * t := neg_le_self (mul_nonneg pos.le ht)
  obtain ⟨ig', bd⟩ := expense t ht
  have ig := (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self ht)).mpr ig'
  have ih := bound.integrable (-t) t
  let u z := (h z).toReal + g z
  have iu : IntervalIntegrable u volume (-t) t := ih.add ig
  have iu' : IntervalIntegrable (fun z => u (z/s)) volume (-(s*t)) (s*t) := by
    simpa [div_eq_inv_mul] using iu.comp_mul_left (c := s⁻¹)
  have yu (z) : f z ≤ ↑(u (z/s)) := by
    dsimp only [u]
    rw [EReal.coe_add, EReal.coe_ennreal_toReal (bound.fin _)]
    simpa only [mul_div_cancel₀ _ pos.ne'] using le (z/s)
  refine (eIntegral_mono yu).trans ?_
  rw [eIntegral_coe iu'.1, EReal.coe_le_coe_iff,
    ← intervalIntegral.integral_of_le st, intervalIntegral.integral_comp_div u pos.ne',
    smul_eq_mul, neg_div, mul_div_cancel_left₀ t pos.ne',
    mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ pos.le
  dsimp only [u]
  rw [intervalIntegral.integral_add ih ig, ← add_assoc]
  apply add_le_add (bound.bound t ht)
  rwa [intervalIntegral.integral_of_le (neg_le_self ht)]

theorem Expense.scale {g : ℝ → ℝ} {C : ℝ} (h : Expense C g) {r : ℝ} (hr : 0 ≤ r) :
    Expense (r*C) (fun z => r * g z) := by
  intro t ht
  obtain ⟨i,e⟩ := h t ht
  refine ⟨Integrable.const_mul i _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left e hr

theorem Expense.sum {ι : Type*} [Fintype ι] {g : ι → ℝ → ℝ} {C : ι → ℝ}
    (h : ∀ j, Expense (C j) (g j)) : Expense (∑ j, C j) (fun z => ∑ j, g j z) := by
  intro t ht
  refine ⟨integrable_finsetSum _ (fun j _ => (h j t ht).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (h j t ht).1)]
  exact Finset.sum_le_sum fun j _ => (h j t ht).2

theorem Reserve.mono {f : ℝ → EReal} {H D H' D' : ℝ} (h : Reserve H D f)
    (e : H ≤ H') (d : D ≤ D') : Reserve H' D' f := by
  intro R hR
  refine (h R hR).trans (EReal.coe_le_coe_iff.mpr ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left e hR) d

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
