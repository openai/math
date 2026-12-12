module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Region

/-!
# Payout and exhaustion

*Arithmetic estimates* H.10: quantitative form of L15862–7, useful also for §K3 profile.

Distance inequalities from two swap experiments add to the register's
full squared length up to error. The cap inequalities then saturate up
to error, determining length too.

Here `v` is *volume* (units of log-cardinality, not divided by r).
Typical use: `ε` little-oh of r, on registers of width big-Oh of r.
All D-arena units. No realization errors in these statements themselves.

Credit cap inequalities and shift formula from §D.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Digit] {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X]

structure Payout (t : Therm) (x : A X) (v ε : ℝ) : Prop where
  caps : Caps t.l t.u x
  lower : t.width ^ 2 * (v - ε) ≤ dist x (A.anchor X t.l) ^ 2
  upper : t.width ^ 2 * (width X - v - ε) ≤ dist x (A.anchor X t.u) ^ 2

namespace Payout

variable {t : Therm} {x : A X} {v ε : ℝ}

theorem mono (h : Payout t x v ε) {δ : ℝ} (hδ : ε ≤ δ) :
    Payout t x v δ :=
  ⟨h.caps,
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hδ _) (sq_nonneg _)).trans h.lower,
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hδ _) (sq_nonneg _)).trans h.upper⟩

variable [Facts]

theorem length (h : Payout t x v ε) :
    |(A.length x - t.l * width X) - t.width * v| ≤ t.width * ε := by
  rcases t.le.eq_or_lt with e|e
  · have hc := h.caps
    rw [e] at hc
    rw [hc.eq_anchor, length_anchor, Therm.width, e]
    simp
  rw [abs_le]
  constructor
  · refine (mul_le_mul_iff_right₀ (sub_pos.mpr e)).mp ?_
    have r := h.lower.trans h.caps.dist_lower
    unfold Therm.width at *
    linear_combination r
  · refine (mul_le_mul_iff_right₀ (sub_pos.mpr e)).mp ?_
    have r := h.upper.trans h.caps.dist_upper
    unfold Therm.width at *
    linear_combination r

theorem cold (h : Payout t x v ε) :
    |dist x (A.anchor X t.l) ^ 2 - t.width ^ 2 * v| ≤ t.width ^ 2 * ε := by
  rw [abs_le]
  constructor
  · linear_combination h.lower
  have r := h.upper.trans h.caps.dist_upper
  unfold Therm.width at *
  linear_combination h.caps.dist_lower + r

theorem hot (h : Payout t x v ε) :
    |dist x (A.anchor X t.u) ^ 2 - t.width ^ 2 * (width X - v)| ≤ t.width ^ 2 * ε := by
  rw [abs_le]
  constructor
  · linear_combination h.upper
  have r := h.lower.trans h.caps.dist_lower
  unfold Therm.width at *
  linear_combination h.caps.dist_upper + r

theorem shift_zero (h : Payout t x v ε) (J : ℝ) :
    |dist (A.shift x (J - t.l)) (A.anchor X 0) ^ 2 -
      (J ^ 2 * (width X - v) + (J + t.width) ^ 2 * v)| ≤
      t.width * (2 * |J| + t.width) * ε := by
  rw [← A.dist_shift_shift _ _ t.l, shift_anchor, shift_shift, zero_add, sub_add_cancel,
    dist_shift_sq, length_anchor]
  have r := (abs_add_le ..).trans (add_le_add h.cold
    (show |(2*J) * ((A.length x - t.l * width X) - t.width * v)| ≤
      2 * |J| * (t.width * ε) by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left h.length (by positivity)))
  rw [abs_le] at r ⊢
  constructor
  · linear_combination r.1
  linear_combination r.2

theorem anchor (A : Arena) (t : Therm) (X : Type) [Alphabet X] [AddCommGroup X] :
    Payout t (A.anchor X t.l) 0 0 := by
  refine ⟨caps_anchor A le_rfl t.le, by simp, ?_⟩
  rw [dist_comm, dist_anchor_sq, Therm.width, sub_zero, sub_zero]

variable {Y : Type} [Alphabet Y] [AddCommGroup Y]

theorem pack {y : A Y} {v' ε' : ℝ} (hx : Payout t x v ε) (hy : Payout t y v' ε') :
    Payout t (x ⊠ y) (v+v') (ε+ε') := by
  refine ⟨hx.caps.pack hy.caps, ?_, ?_⟩
  · rw [A.anchor_prod, sq_pack]
    linear_combination hx.lower + hy.lower
  rw [A.anchor_prod, sq_pack, width_prod]
  linear_combination hx.upper + hy.upper

theorem thru (hx : Payout t x v ε) (e : X ≃+ Y) :
    Payout t (run e.toEquiv x) v ε := by
  refine ⟨hx.caps.run _, ?_, ?_⟩
  · rw [← A.run_anchor e.toEquiv, dist_run]
    exact hx.lower
  rw [← A.run_anchor e.toEquiv, dist_run, ← width_congr e.toEquiv]
  exact hx.upper

omit [Facts] in
/-- Use even with multiple sources of error:
distance lower bounds before squaring (e.g. actual swap and propagation
of scalar distances). -/
theorem of_dist (hc : Caps t.l t.u x) {b δ : ℝ} (v0 : 0 ≤ v) (vw : v ≤ width X)
    (hb : √(width X) ≤ b) (hδ : 0 ≤ δ)
    (low : t.width * √v ≤ dist x (A.anchor X t.l) + t.width * δ)
    (high : t.width * √(width X-v) ≤ dist x (A.anchor X t.u) + t.width * δ) :
    Payout t x v (2*b*δ) := by
  have t0 := t.width_nonneg
  have r {d u : ℝ} (u0 : 0 ≤ u) (ub : u ≤ width X)
      (hd : t.width * √u ≤ d + t.width * δ) :
      t.width^2 * (u - 2*b*δ) ≤ d^2 := by
    have p := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ t.width * √u by positivity)
    have q := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt ub).trans hb)
      (show 0 ≤ t.width^2*δ by positivity)
    linear_combination
      2*p + 2*q + sq_nonneg (d - t.width*√u) - t.width^2 * Real.sq_sqrt u0
  exact ⟨hc,r v0 vw low,r (sub_nonneg.mpr vw) (sub_le_self _ v0) high⟩

end Payout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
