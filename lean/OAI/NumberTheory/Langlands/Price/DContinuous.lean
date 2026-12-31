module

public import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.D

/-!
# Window costs are continuous
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Price
open Filter Topology

variable {C : TriCat.{0}} {P Q : Price C} {d ε : ℝ}

/-- A lower bound on `Q.D` by the cut in `P`. -/
theorem Disp.D_lower (h : P.Disp Q 1) (z : P.Error Q.Z ε) (he : 0 ≤ ε)
    (p : ℝ) (X : C) :
    P.D p X - ε * P.mass X ≤ Q.D p X := by
  refine le_trans ?_ (Q.turnIm_le_D_of_ext (P.cut p X).ext
    (fun _ a => Q.high_mono (h.high (P.cut p X).high) a.le)
    (h.low (P.cut p X).low))
  rw [sub_le_comm, Price.D, ← turnIm_sub]
  refine (le_of_abs_le (abs_turnIm_le ..)).trans ?_
  rw [norm_sub_rev]
  exact (z _).trans (mul_le_mul_of_nonneg_left (P.mass_upper_le ..) he)

theorem Close.abs_D (h : P.Close Q d) (hd : d ≤ 1) (p : ℝ) (X : C) :
    |Q.D p X - P.D p X| ≤ (Real.exp d - 1) * (Real.exp d * P.mass X) := by
  have e := Real.one_le_exp h.nonneg
  have e0 := sub_nonneg.mpr e
  have g := h.disp.mono hd
  rw [abs_le]
  constructor
  · linarith [g.D_lower h.error e0 p X, mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (P.mass_nonneg X) e) e0]
  · linarith [g.symm.D_lower h.error' e0 p X,
      mul_le_mul_of_nonneg_left (h.mass X) e0]

theorem Close.abs_r (h : P.Close Q d) (hd : d ≤ 1) (p : ℝ) (X : C) :
    |Q.r p X - P.r p X| ≤ 2 * ((Real.exp d - 1) * (Real.exp d * P.mass X)) := by
  rw [Q.r_eq, P.r_eq, add_sub_add_comm, two_mul]
  exact (abs_add_le ..).trans (add_le_add (h.abs_D hd ..) (h.abs_D hd ..))

theorem continuous_D_price (p : ℝ) (X : C) : Continuous (fun P : Price C => P.D p X) := by
  rw [continuous_iff_continuousAt]
  intro P
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε e
  let f (d) := (Real.exp d - 1) * (Real.exp d * P.mass X)
  have t : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (show ContinuousWithinAt f (Set.Ioi 0) 0 by fun_prop).tendsto
  obtain ⟨d, ⟨d0, d1⟩, de⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (t.eventually (gt_mem_nhds e))).exists
  exact (P.eventually_close d0).mono fun Q h => by
    rw [Real.dist_eq]
    exact (h.abs_D d1 ..).trans_lt de

theorem continuous_r_price (p : ℝ) (X : C) : Continuous (fun P : Price C => P.r p X) := by
  simp_rw [r_eq]
  exact (continuous_D_price p X).add (continuous_D_price (p+1) X)

end OAI.NumberTheory.Langlands.Price
