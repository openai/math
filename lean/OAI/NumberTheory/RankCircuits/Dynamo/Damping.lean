module
public import OAI.NumberTheory.RankCircuits.Dynamo.Template

/-!
Attenuating an oscillator.
`netCap` bound on survival time (via barrier).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open Tally NSA Growth ScaleSeq Igneous

@[trop_unfold] def netCap : ℝˢ := W^100
@[internal, trop_unfold] def Damp (r : ℝˢ) := 0 ≤ r ∧ r ≤ 1 / Q 4
theorem damp_zero : Damp 0 := by unfold Damp; trop

namespace Template

/-- Forward multiplier, including for the activation loss. -/
@[internal] def gain (e : Template) (r : ℝˢ) (v : Site) :=
  1 - (e.dist r v).c

namespace Good

variable {e : Template} (h : e.Good) {v : Site} {r : ℝˢ}

@[internal] private def mass (e : Template) (r : ℝˢ) (v : Site) : ℝˢ := ★(e.mass r v)

include h

private theorem mass_bounds (t : e.On v) (r0 : 0 ≤ r) :
    wireMin ≤ mass e r v ∧ mass e r v ≤ 2 + r := by
  have w := wireMin_pos
  standardize with h t w r0
  exact h.mass_bounds t w r0

private theorem dist_bounds (t : e.On v) (r0 : 0 ≤ r) :
    wireMin ≤ (e.dist r v).a * mass e r v ∧
    wireMin ≤ (e.dist r v).b * mass e r v ∧
    (e.dist r v).c * mass e r v ≤ r := by
  have w := wireMin_pos
  standardize with h t w r0
  obtain ⟨a,b,c⟩ := h.proportions t w r0
  obtain ⟨x,y,_,_⟩ := h.bounds t
  exact ⟨(x.trans y).trans a.ge, x.trans b.ge,
    c.le.trans (mul_le_of_le_one_right r0 (h.feedback t w).2.2)⟩

theorem bounds (t : e.On v) (d : Damp r) :
    1 / W^2 ≤ (e.dist r v).a ∧ 1 / W^2 ≤ (e.dist r v).b ∧
    (e.dist r v).c ≤ W^2 * r ∧ 1/2 ≤ e.gain r v ∧ e.gain r v ≤ 1 := by
  unfold gain
  trop [mass_bounds h t d.1, dist_bounds h t d.1]

theorem no_feed (t : e.On v) :
    (e.dist 0 v).c = 0 ∧ e.gain 0 v = 1 := by
  unfold gain
  trop [h.bounds t damp_zero]

theorem forward (t : e.On v) (d : Damp r) :
    (e.dist r v).a = e.gain r v * (e.dist 0 v).a ∧
    (e.dist r v).b = e.gain r v * (e.dist 0 v).b := by
  have w := wireMin_pos
  have r0 := d.1
  standardize with h t w r0
  obtain ⟨a,b,c⟩ := h.proportions t w r0
  obtain ⟨x,y,_⟩ := h.proportions t w (r:=0) le_rfl
  have p := w.trans_le (h.mass_bounds t w r0).1
  have m : (1-(e.dist r v).c) * e.mass r v = e.mass 0 v := by cash unfold [Spec.Term.mass]
  constructor <;> cash


theorem avg_split (t : e.On v) (d : Damp r) (f : Pin → ℝˢ) :
    (e.dist r v).avg f =
    e.gain r v * (e.dist 0 v).avg f + (e.dist r v).c * f .c := by
  cash [(h.forward t d).1,(h.forward t d).2,(h.no_feed t).1] unfold [Weights.avg,Weights.avg3]

theorem E_split (t : e.On v) (d : Damp r) {g : Scale} (f : Pin → g.R) :
    (e.dist r v).E f =
    g.res (e.gain r v) * (e.dist 0 v).E f + g.res (e.dist r v).c * f .c := by
  obtain ⟨a,b⟩ := h.forward t d
  have m : g.Mod (e.gain r v) := by unfold gain; trop
  rw [Weights.E,Weights.E,a,b,(h.no_feed t).1,
    Scale.res_mul m (show g.Mod (e.dist 0 v).a by trop),
    Scale.res_mul m (show g.Mod (e.dist 0 v).b by trop),Scale.res_zero]
  ring

theorem barrier_bounds (v : Site) : 0 ≤ e.barrier v ∧ e.barrier v ≤ netCap := by
  have b : 2 * ((depthMax : ℝˢ) + 1) * (spanMax:ℝˢ)^2 ≤ netCap := by trop
  standardize with h b
  exact ⟨(h.barrier_bounds v).1, (h.barrier_bounds v).2.trans b⟩


theorem barrier_step (t : e.On v) (d : Damp r) :
    (e.dist r v).avg (fun p => e.barrier (e.wire v p)) + 1 ≤ e.barrier v := by
  have m : 0 ≤ (e.dist 0 v).avg (fun p => e.barrier (e.wire v p)) := by
    focus_sum; exact fun _ => (h.barrier_bounds _).1
  have b : (e.dist 0 v).avg (fun p => e.barrier (e.wire v p)) + 2 ≤ e.barrier v := by
    have w := wireMin_pos
    change (e.dist 0 v).avg3
      (e.barrier (e.prev v)) (e.barrier (e.next v)) (e.barrier (e.back v)) + 2 ≤ _
    standardize with h t w
    exact h.barrier_step t w
  have s := h.bounds t d
  rw [h.avg_split t d]
  have := mul_le_of_le_one_left m s.2.2.2.2
  trop [h.barrier_bounds (e.wire v .c)]

theorem weight_est (t : e.On v) (d : Damp r) :
    r ^ depthMax * wireMin ≤ e.weight r v ∧ e.weight r v ≤ 3 := by
  have m := mass_bounds h t d.1
  have w := wireMin_pos
  have r0 := d.1
  have r1 : r ≤ 1 := by trop
  standardize with m w r0 r1
  unfold Spec.Term.weight
  constructor
  · exact mul_le_mul (pow_le_pow_of_le_one r0 r1 (Nat.sub_le ..)) m.1 w.le (pow_nonneg r0 _)
  · exact le_trans (mul_le_of_le_one_left (w.le.trans m.1) (pow_le_one₀ r0 r1)) (by trop)


omit h in
private theorem pow_decay (i : ℕ) (hi : 4 ≤ i) :
    1 / Q (i+1) ≤ (1 / Q i)^depthMax * wireMin := by
  have pw : 0 < W := by trop
  have pi := Q_pos i
  have pj := Q_pos (i+1)
  have lw : hlog W = 1024 * hlog (Q 0) := by
    unfold W U; standardize; rw [Real.log_pow]
  have est : (depthMax:ℝˢ) * hlog (Q i) + hlog W ≤ hlog (Q (i+1)) := by
    trop [logQ_gap (show 1 < i by omega), logQ_gap (show i < i+1 by omega)]
  unfold wireMin
  standardize with est pw pi pj
  simp only [one_div,inv_pow, ← mul_inv]
  rw [inv_le_inv₀ pj (by positivity),
      ← Real.log_le_log_iff (by positivity) pj,
      Real.log_mul (pow_pos pi _).ne' pw.ne', Real.log_pow]
  exact est

theorem weight_lower (t : e.On v) (i : ℕ) (hi : 4 ≤ i) :
    1 / Q (i+1) ≤ e.weight (1/Q i) v := by
  have d : Damp (1 / Q i) := ⟨by trop,
    one_div_le_one_div_of_le (Q_pos _) (Q_strictMono.monotone hi)⟩
  exact (pow_decay i hi).trans (h.weight_est t d).1


open scoped Classical in
theorem symmetry (t : e.On v) (d : Damp r) {u} (s : e.On u) :
    e.weight r v * (e.dist r v).avg (fun p => if u = e.wire v p then 1 else 0) =
    e.weight r u * (e.dist r u).avg (fun p => if v = e.wire u p then 1 else 0) := by
  have same (a b : Site) :
      (if a = b then (1 : ℝˢ) else 0) = ★(if a = b then (1 : ℝ) else 0) := by
    by_cases hab : a = b
    · subst b
      rw [ite_eq_left rfl]
      standardize
      simp
    · rw [ite_eq_right hab]
      standardize with hab
      simp [hab]
  change e.weight r v * (e.dist r v).avg3
      (if u = e.prev v then 1 else 0) (if u = e.next v then 1 else 0)
      (if u = e.back v then 1 else 0) =
    e.weight r u * (e.dist r u).avg3
      (if v = e.prev u then 1 else 0) (if v = e.next u then 1 else 0)
      (if v = e.back u then 1 else 0)
  simp only [same]
  have w := wireMin_pos
  have r0 := d.1
  standardize with h w r0 t s
  exact h.symmetry w r0 t s

end Good
end Template
end OAI.NumberTheory.RankCircuits.Dynamo
