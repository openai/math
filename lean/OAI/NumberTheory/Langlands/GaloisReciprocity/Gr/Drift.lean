module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Stack
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Cost of graded cuts and sweep errors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} {A : R.Bundle}

theorem fee_dPlus [R.Coherent] (x : A.Cut) : A.d x ≤ ↑(A.dPlus 0) := by
  simpa using A.net_le_dPlus 0 x

namespace Layer

variable (L : Layer A)

theorem deg : L.K.deg = (A.d L.hi).toReal - (A.d L.lo).toReal := by
  have e := L.d_print ⊤
  rw [Slice.print_top, L.K.d_top] at e
  rw [Layer.hi, e, EReal.toReal_add (A.d_ne_top _) (Bundle.d_ne_bot.mpr L.low.rational)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe, add_sub_cancel_left]

theorem plus [R.Coherent] (h : A.Neutral) {z : ℝ} (hz : ↑(-z : ℝ) ≤ A.d L.lo) :
    L.K.dPlus 0 ≤ z := by
  rw [Bundle.dPlus_eq_profit]
  refine L.K.degree.profit_le fun x => ?_
  change L.K.d x - (0 * R.rank x.obj : ℝ) ≤ _
  rw [zero_mul, EReal.coe_zero, sub_zero]
  have hu : ↑(-z : ℝ) + L.K.d x ≤ 0 := by
    refine (add_le_add hz le_rfl).trans ?_
    rw [← L.d_print]
    exact h.nonpos _
  simpa only [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add, add_zero]
    using add_le_add (le_refl (z : EReal)) hu

end Layer

namespace Stack

variable {n : ℕ} (s : Stack A n)

theorem Good.deg {s : Stack A n} (h : s.Good) : s.Y.deg = A.deg := by
  rw [s.bus.deg]

  simp only [Layer.deg]
  rw [h.telescope (fun x => (A.d x).toReal), A.d_top, A.d_bot,
    EReal.toReal_coe, EReal.toReal_zero, sub_zero]

theorem Good.plus [R.Coherent] {s : Stack A n} (h : s.Good) (ha : A.Neutral)
    (z : Fin n → ℝ) (hz : ∀ i, ↑(-z i : ℝ) ≤ A.d (s.c i.castSucc)) :
    s.Y.dPlus 0 ≤ ∑ i, z i := by
  rw [s.bus.plus]
  exact Finset.sum_le_sum fun i _ => (s.L i).plus ha (by rw [h.lo]; exact hz i)

variable {v : R.Place} (σ : Specialization v) [σ.Good] (a b : ℝ)

/-- Error comparing the two orders of grading and specialization. -/
def drift (x : A.Cut) : ℝ :=
  gap (σ.sp a b s.Y (s.dry x)) (s.wet v a b (σ.sp a b A x))

omit [σ.Good] in
theorem drift_nonneg (x : A.Cut) : 0 ≤ s.drift σ a b x := gap_nonneg ..

theorem drift_eq (x : A.Cut) :
    s.drift σ a b x = ∑ i,
      gap (σ.sp a b (s.L i).K ((s.L i).dry.cut x))
        (((s.L i).wet v a b).cut (σ.sp a b A x)) := by
  rw [drift, dry, wet, Bus.sp_cash, (s.bus.equal_wet v a b).gap]

namespace Good

variable {s}

theorem fee_drift (h : s.Good) {x : A.Cut} {z : ℝ} (hx : ↑z ≤ A.d x) :
    ↑(z + s.drift σ a b x : ℝ) ≤ s.Y.d (s.dry x) := by

  have hb : A.d x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hx
  have hr := Bundle.d_ne_bot.mp hb
  have hz : z ≤ (A.d x).toReal := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal (A.d_ne_top _) hb]
  have e := h.telescope (fun y => (A.d (x ⊓ y)).toReal)
  rw [inf_top_eq, inf_bot_eq, A.d_bot, EReal.toReal_zero, sub_zero] at e
  refine (EReal.coe_le_coe (add_le_add hz le_rfl)).trans ?_
  rw [← e, drift_eq, ← Finset.sum_add_distrib]
  refine s.bus.fare _ _ fun i => ?_
  have u := (s.L i).sweep_cost σ a b hr
  rw [le_sub_iff_add_le', ← EReal.coe_le_coe_iff,
    EReal.coe_toReal ((s.L i).K.d_ne_top _)
      (Bundle.d_ne_bot.mpr ((s.L i).rational_cut hr))] at u
  exact u

theorem drift_hist (h : s.Good) (x : A.Cut) :
    s.drift σ a b x ≤ ∑ i : Fin n,
      (rk (σ.sp a b A x ⊓ σ.sp a b A (s.c i.castSucc)) -
        v.weight * width a b * rk (x ⊓ s.c i.castSucc)) := by
  rw [drift_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← h.lo]
  exact (s.L i).sweep_flat ..

end Good
end Stack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
