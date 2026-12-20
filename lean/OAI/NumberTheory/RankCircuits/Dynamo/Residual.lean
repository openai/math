/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Movement

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

def factor (m : ℕˢ) := 20*(1 - rn m / rn iters + pull)

@[legal] theorem legal_factor : Legal factor := by
  unfold factor; simp_rw [div_eq_mul_inv]; legal

theorem factor_lower {m} (l : m ≤ iters) : 20*pull ≤ factor m := by
  unfold factor
  have a : rn m / rn iters ≤ 1 := by xrtrop +cash
  cash

theorem factor_decay {m} (l : m+1 ≤ iters) :
    (1-pull) * (factor m * (1+pull^2)) ≤ factor (m+1) := by
  have step : factor (m+1) = factor m - 20/rn iters := by
    unfold factor; rw [show rn (m+1) = rn m + 1 by xrtrop +cash]
    ring
  have b : 20/rn iters ≺ pull^2 := by rtrop
  xtrop [factor_lower (show m ≤ iters by xrtrop +cash),p_est]

namespace Voice
variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

theorem mean_local (i : ℕˢ) {x y} (rx : Room x) (ry : Room y)
    {t C} (close : ∀ s, |s - t| ≤ 8*T → (v.knot x s).d (v.knot y s) ≤ C) :
    (v.mean i x t).d (v.mean i y t) ≤ C := by
  apply v.mean_pair i rx t ry (close _ (by trop))
  intro r hr
  apply (v.same_interval rx.short (len_bounds i) t ry.short hr.le).cap
  · exact close _ (by trop [tick_bound (hr.le.trans (len_bounds _).2)])
  have b := tick_bound (show len i - r ≤ spanMax by xrtrop +cash)
  exact close _ (by trop)

namespace Bound

variable {v} {i : ℕˢ} {B : ℝˢ → 𝕜} (h : v.Bound i B)
include h

theorem successive : ∀ n t, (n ≤ iters ∧ Here t) →
    (v.knot (pass i (n+1)) t).d (v.knot (pass i n) t) ≤ factor n * B t := by
  have lf : Legal B := h.env.legal_B
  refine surplus2 _ _ _ (by legal) (by legal) (by legal) ?_ ?_
  · refine codeMask _ _ _ ?_ (encodeTest _)
    refine v.codeDD _ _ (by unfold pass; is_internal) (by unfold pass; is_internal) (by is_internal) ?_
    code_via [encodeNat (fun x => ifst x) iters (by xtrop +cash),
      h.env.coded.pull (fun x => isnd x)]
    intro x y e b p q; rw [e p.1 q.1,b]
  rintro M p H n t ⟨k,a⟩
  have pos := h.env.pos a
  have x := room_pass h.limit (show n+1 ≤ iters+1 by xrtrop +cash only [k])
  have y := room_pass h.limit (show n ≤ iters+1 by xrtrop +cash only [k])
  by_cases d : Deep t
  swap
  · have diam := v.distance x.short.good y.short.good a.wide
    have lb := mt (h.env.deep a) d
    rtrop only [diam,p,lb,factor_lower k]
  rcases back n with rfl|⟨m,rfl⟩
  · rw [pass_zero]
    have f : 9 ≤ factor 0 := by unfold factor; xrtrop +cash only
    cash only [p,pos,f,h.movement (show 0+1 ≤ iters+1 by xrtrop +cash) a]
  have l : m ≤ iters := by xrtrop +cash only [k]
  have b {s} (n : |s - t| ≤ 8*T) :
      (v.knot (pass i (m+1)) s).d (v.knot (pass i m) s) ≤
        factor m * (1+pull^2)*B t + M := by
    apply (H m s ⟨l,d.here n⟩).trans
    rw [mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (h.env.ratio d n)
      (by cash [p_est.1,factor_lower l])) _
  have z := v.mean_local (i+1) y (room_pass h.limit (by xrtrop +cash only [k]))
    (fun _ => b)
  rw [v.pass_step h.limit k, v.pass_step h.limit l]
  apply lt_of_le_of_lt (Pt.d_seg_diag _ _ _ _ p_bounds.1 p_bounds.2)
  simp only [Pt.d_self,mul_zero,add_zero]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left z (sub_nonneg.mpr p_bounds.2))
  rw [mul_add,← mul_assoc]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (factor_decay k) pos.le)
    (by cash [p_est.1])

theorem residual {t} (a : Here t) :
    v.error (i+1) (shape (i+1)) t ≤ 40*pull * B t := by
  rw [error,← pass_last]
  apply (Pt.d_triangle _ (v.knot (pass i (iters+1)) t) _).trans
  rw [Pt.d_comm]
  apply le_trans (add_le_add_left (h.successive iters t ⟨le_rfl,a⟩) _)
  have f : factor iters = 20*pull := by
    rw [factor, div_self (show rn iters ≠ 0 by xrtrop +cash only [iters_cast])]; ring
  have m := h.movement le_rfl a
  rw [v.pass_step h.limit le_rfl] at m ⊢
  rw [Pt.d_seg_end _ _ p_bounds.1 p_bounds.2] at m
  rw [f,Pt.d_seg_start _ _ p_bounds.1 p_bounds.2]
  xtrop [h.env.pos a,p_est]

end Bound
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
