module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Conductor
public import OAI.NumberTheory.RankCircuits.LT.Base.Reps

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}


namespace Spot
open IsUltrametricDist

lemma reply (v : Spot K (some p)) (gp : Good K p) {x : v.F} (hx : ‖x‖ ≤ 1) :
    ∑ s ∈ v.reps, v.ψ (x / v.pi.val * s) = if ‖x‖ < 1 then (v.size : ℂ) else 0 := by
  have t : ‖x‖ < 1 ↔ ∀ y, ‖y‖ ≤ 1 → v.ψ (x / v.pi.val * y) = 1 := by
    rw [gp.conductor, gp.bound,norm_div,Spot.coe_pi,div_le_one v.norm_p_pos]
  split
  next h =>
    rw [Finset.sum_congr rfl (fun s hs => (t.mp h) s (v.reps_norm hs))]
    simp [v.card_reps gp]
  next h =>
    rw [t] at h
    push Not at h
    obtain ⟨y,hy,ne⟩ := h
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    rw [mul_zero,sub_mul,one_mul,sub_eq_zero,Finset.mul_sum]
    have m (k : v.F) (hk : ‖k‖ ≤ 1) s (hs : s ∈ v.reps) : v.round (k+s) ∈ v.reps :=
      v.round_mem ((norm_add_le_max _ _).trans (max_le hk (v.reps_norm hs)))
    have e (k l : v.F) (hl : k = -l) s (hs : s ∈ v.reps) :
        v.round (k + v.round (l+s)) = s := by
      apply v.round_eq_of_mem hs
      rw [Metric.mem_ball,← dist_add_left l,← add_assoc,hl,add_neg_cancel,zero_add,dist_comm]
      exact v.round_ball _
    refine Finset.sum_nbij' _ _ (m y hy) (m (-y) (by simpa))
      (e _ _ rfl) (e _ _ (neg_neg y).symm) fun s _ => ?_
    rw [← AddChar.map_add_eq_mul,← mul_add, ← div_eq_one_iff_eq (v.ψ.val_isUnit _).ne_zero,
        ← AddChar.map_sub_eq_div,← mul_sub,div_mul_eq_mul_div]
    apply v.ψ_of_norm_le_one
    rw [norm_div,norm_mul,coe_pi,div_le_one v.norm_p_pos]
    refine (mul_le_of_le_one_left (norm_nonneg _) hx).trans ?_
    rw [← gp.bound, ← dist_eq_norm]
    exact v.round_ball _

end Spot
end OAI.NumberTheory.RankCircuits.LT
