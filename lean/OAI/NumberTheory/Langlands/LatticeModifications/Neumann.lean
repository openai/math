module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerPole
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Iteration in matrix families with pole bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology

variable {n : ℕ} {E R : Type} [NormedCommRing R]
variable {a b : ℝ}

namespace MatFamily

lemma eq_of_pole {x y : MatFamily n E R} (h : ∀ r, (x-y).Pole r) : x = y := by
  ext e i j
  by_contra he
  obtain ⟨r,hr⟩ := (Real.tendsto_exp_atBot.eventually
    (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr he)))).exists
  exact (h r e i j).not_gt hr

lemma Pole.symm {x y : MatFamily n E R} (h : (x-y).Pole a) : (y-x).Pole a := by
  simpa using h.neg

variable [IsUltrametricDist R] [CompleteSpace R]

lemma iterate_limit (x : ℕ → MatFamily n E R)
    (hb : 0 < b) (h : ∀ m, (x m - x (m+1)).Pole (a-m*b)) :
    ∃ y, ∀ m, (x m - y).Pole (a-m*b) := by
  have step (m k : ℕ) (hmk : m ≤ k) : (x m - x k).Pole (a-m*b) := by
    induction k, hmk using Nat.le_induction with
    | base => simpa using Pole.zero
    | succ k hk ih => exact ih.trans ((h k).mono (by gcongr))
  have converges (e : E) (i j) : ∃ z : R, ∀ m, ‖x m e i j - z‖ ≤ Real.exp (a-m*b) := by
    have hc : CauchySeq fun m => x m e i j := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨r,hr⟩ := (Real.tendsto_exp_atBot.eventually (gt_mem_nhds hε)).exists
      obtain ⟨m,hm⟩ := exists_nat_gt ((a-r)/b)
      rw [div_lt_iff₀ hb] at hm
      refine ⟨m, fun k hk => ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact (step m k hk e i j).trans_lt
        (lt_trans (Real.exp_lt_exp.mpr (show a-m*b < r from by linarith)) hr)
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨z, fun m => le_of_tendsto (tendsto_const_nhds.sub hz).norm
      (eventually_atTop.mpr ⟨m, fun k hk => step m k hk e i j⟩)⟩
  choose y hy using converges
  exact ⟨fun e => Matrix.of (y e),fun m e i j => hy e i j m⟩

/-- Ultrametric contraction on a pole ball.
The step bound here may be required for all pairs at sufficiently small distance,
rather than just within the ball. -/
lemma existsUnique_iterate (f : MatFamily n E R → MatFamily n E R)
    (hb : 0 < b) (h : ∀ {x y c}, c ≤ a → (x-y).Pole c → (f x - f y).Pole (c-b))
    (z) (hz : (z - f z).Pole a) :
    ∃! x, (z-x).Pole a ∧ f x = x := by
  let u m := f^[m] z
  have us m : f (u m) = u (m+1) := (Function.iterate_succ_apply' ..).symm
  have hb' (m : ℕ) : a-m*b ≤ a := sub_le_self _ (by positivity)
  have hstep (m : ℕ) {x} (hx : (u m - x).Pole (a-m*b)) :
      (u (m+1) - f x).Pole (a-((m+1 : ℕ) : ℝ)*b) := by
    rw [← us]
    exact (h (hb' m) hx).mono (by push_cast; apply le_of_eq; ring)
  obtain ⟨x,hx⟩ := iterate_limit (a := a) u hb fun m => by
    induction m with
    | zero => simpa [u] using hz
    | succ m ih => rw [← us (m+1)]; exact hstep _ ih
  refine ⟨x, ⟨by simpa [u] using hx 0,?_⟩,?_⟩
  · apply eq_of_pole
    intro r
    obtain ⟨m,hm⟩ := exists_nat_gt ((a-r)/b)
    rw [div_lt_iff₀ hb] at hm
    exact ((hstep m (hx m)).symm.trans (hx _)).mono (by push_cast; linarith)
  · rintro y ⟨hy,hfy⟩
    have hu (m : ℕ) : (u m - y).Pole (a-m*b) := by
      induction m with
      | zero => simpa [u] using hy
      | succ m ih => rw [← hfy]; exact hstep _ ih
    apply eq_of_pole
    intro r
    obtain ⟨m,hm⟩ := exists_nat_gt ((a-r)/b)
    rw [div_lt_iff₀ hb] at hm
    exact ((hu m).symm.trans (hx m)).mono (by linarith)


end MatFamily

namespace Gauge

variable [IsUltrametricDist R] [CompleteSpace R]

/-- Stability of invertibility under a deep enough perturbation. -/
lemma Pole.perturb {g : Gauge n E R} (hg : g.Pole a) (ha : 0 ≤ a) (hb : a < b)
    {z} (hz : MatFamily.Pole (matrix g - z) (-b)) :
    ∃ g', g.Agrees g' (b - 2*a) ∧ matrix g' = z := by
  let u := matrix g⁻¹
  let f x := u + u * (matrix g - z) * x
  obtain ⟨x,hux,hx⟩ := (MatFamily.existsUnique_iterate (a := -(b-2*a)) f
    (sub_pos.mpr hb)
    (fun {_ _ _} _ h => by
      dsimp only [f]; rw [add_sub_add_left_eq_sub, ← mul_sub]
      exact ((hg.2.mul hz).mul h).mono (by linarith))
    u (by
      apply MatFamily.Pole.symm
      dsimp only [f]; rw [add_sub_cancel_left]
      exact ((hg.2.mul hz).mul hg.2).mono (by linarith))).exists
  have hzx : z*x = 1 := by
    have := congrArg (matrix g * ·) hx
    dsimp only [f,u] at this
    rw [mul_add, ← mul_assoc, ← mul_assoc, matrix_mul_matrix_inv, one_mul, sub_mul] at this
    exact sub_right_injective (eq_sub_of_add_eq' this)
  have hxz : x*z = 1 := funext fun e => mul_eq_one_comm.mp (congrFun hzx e)
  exact ⟨ofMatrix z x hzx hxz, ⟨hz.mono (by linarith),hux⟩, rfl⟩

end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications
