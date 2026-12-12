module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Elementary bounds

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Filter

variable {σ ι F : Type} {a b : ℝ}

lemma CoeffBound.weaken {P : MvPolynomial σ ℤ} (h : CoeffBound a P)
    (hab : a ≤ b) : CoeffBound b P :=
  fun d => (h d).trans (Real.exp_le_exp.mpr hab)

lemma SizeBound.weaken {P : MvPolynomial σ ℤ} (h : SizeBound a P)
    (hab : a ≤ b) : SizeBound b P :=
  ⟨h.1.trans hab, h.2.weaken (sub_le_sub_right hab _)⟩

lemma eventually_size (P : MvPolynomial σ ℤ) : ∀ᶠ q in atTop, SizeBound q P := by
  obtain ⟨c,hc⟩ := (P.support.finite_toSet.image (fun d => ‖P.coeff d‖)).bddAbove
  filter_upwards [eventually_ge_atTop (P.totalDegree : ℝ),
    eventually_ge_atTop (c + P.totalDegree)] with q hq hq'
  refine ⟨hq, fun d => ?_⟩
  by_cases hd : P.coeff d = 0
  · simp [hd, (Real.exp_pos _).le]
  have : ‖P.coeff d‖ ≤ c := hc ⟨d, MvPolynomial.mem_support_iff.mpr hd, rfl⟩
  exact le_trans (by linarith) (Real.add_one_le_exp _)

lemma Separates.weaken [NormedField F] {x : σ → F} {K : ℝ}
    (h : Separates x b K) (hK : 1 ≤ K) (hab : a ≤ b) : Separates x a K := by
  intro P hP hs
  apply lt_of_le_of_lt _ (h P hP (hs.weaken (Real.rpow_le_rpow_of_exponent_le hK hab)))
  exact Real.exp_le_exp.mpr (neg_le_neg
    (Real.rpow_le_rpow_of_exponent_le hK (sub_le_sub_left hab _)))

lemma Low.weaken [Field F] [CharZero F] {x : σ → F}
    (h : Low a x) (hab : a ≤ b) : Low b x := by
  obtain ⟨E,hf,hd,hmem,hht⟩ := h
  exact ⟨E,hf,hd.trans hab,hmem,fun i => (hht i).trans hab⟩

lemma LowPoly.weaken [Field F] [CharZero F] {P : MvPolynomial σ F}
    (h : LowPoly a P) (hab : a ≤ b) : LowPoly b P :=
  ⟨h.1.trans hab, h.2.weaken hab⟩

namespace Equations

variable {idx : σ → ι} {e : Equations idx}

lemma Bounded.weaken (h : e.Bounded a) (hab : a ≤ b) : e.Bounded b :=
  fun i => (h i).weaken hab

lemma Costs.weaken [Fintype ι] (h : e.Costs a) (hab : a ≤ b) : e.Costs b where
  bounded := h.bounded.weaken hab
  bound_D := h.bound_D.weaken hab
  degree := h.degree.trans hab
  height hz := (h.height hz).trans (mul_le_mul_of_nonneg_right hab
    (add_nonneg zero_le_one (Arith.affineHeight_nonneg _)))

end Equations
end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
