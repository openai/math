module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Tail
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays

/-!
# Tails under ray flows

Contraction, and fee of a ray step independent of starting point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

open scoped NNReal

private lemma bounded_doubling {α : Type*} (f : α → ℝ) (C : ℝ) (h : ∀ a, f a ≤ C)
    (d : ∀ a, ∃ b, 2 * f a ≤ f b) (a : α) : f a ≤ 0 := by
  let : Nonempty α := ⟨a⟩
  have hb : BddAbove (Set.range f) := ⟨C, Set.forall_mem_range.mpr h⟩
  refine (le_ciSup hb a).trans ?_
  have : (⨆ a, f a) ≤ (⨆ a, f a) / 2 := ciSup_le fun a =>
    let ⟨b, e⟩ := d a
    (le_div_iff₀' zero_lt_two).mpr (e.trans (le_ciSup hb b))
  linarith

variable {X : Type*} [MetricSpace X] [Space X] [CompleteSpace X]

namespace Ray

variable (r : Ray X)

private lemma midpoint_flow (t : ℝ≥0) (x : X) :
    chord x (r.flow (t + t) x) halfTime = r.flow t x := by
  symm
  apply eq_chord
  · rw [dist_comm, dist_flow, dist_flow, NNReal.coe_add, coe_halfTime]
    exact le_of_eq (by ring)
  · rw [dist_flow, flow_add, dist_flow, NNReal.coe_add, coe_halfTime]
    exact le_of_eq (by ring)

variable [Tail X]

lemma tailNorm_flow_le (t : ℝ≥0) (x y : X) (s : ℝ) :
    tailNorm (r.flow t x) (r.flow t y) s ≤ tailNorm x y s := by
  refine sub_nonpos.mp (bounded_doubling (fun t => tailNorm (r.flow t x) (r.flow t y) s - tailNorm x y s)
    (dist x y) ?_ ?_ t)
  · exact fun t => (sub_le_self _ (tailNorm_nonneg ..)).trans
      ((tailNorm_le_dist ..).trans (r.dist_flow_le t x y))
  · intro t
    refine ⟨t+t, ?_⟩
    have h := tFee_chord_le' x (r.flow (t+t) x) y (r.flow (t+t) y) s halfTime
    rw [midpoint_flow, midpoint_flow, coe_halfTime] at h
    linear_combination 2 * h

lemma tailNorm_flow_eq (t : ℝ≥0) (x y : X) (s : ℝ) :
    tailNorm x (r.flow t x) s = tailNorm y (r.flow t y) s := by
  refine sub_eq_zero.mp <| abs_nonpos_iff.mp <| bounded_doubling
    (fun p : ℝ≥0 × ℝ => |tailNorm x (r.flow p.1 x) p.2 - tailNorm y (r.flow p.1 y) p.2|)
    (dist x y + dist x y) ?_ ?_ (t,s)
  · exact fun p => (tailNorm_lip_pair ..).trans (add_le_add le_rfl (r.dist_flow_le p.1 x y))
  · rintro ⟨t,s⟩
    refine ⟨(t+t,2*s), ?_⟩
    dsimp only
    have dbl (z : X) : tailNorm z (r.flow (t+t) z) (2*s) = 2 * tailNorm z (r.flow t z) s := by
      have h := tailNorm_chord z (r.flow (t+t) z) (2*s) halfTime
      rw [midpoint_flow, coe_halfTime, show 1/2 * (2*s) = s by ring] at h
      linarith
    rw [dbl, dbl, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]

lemma tailNorm_flow (t : ℝ≥0) (x : X) (s : ℝ) :
    tailNorm x (r.flow t x) s = tailNorm (r 0) (r t) s := by
  rw [r.tailNorm_flow_eq t x (r 0), flow_ray, zero_add]

end Ray

namespace Line

variable [Tail X] (l : Line X)

lemma tailNorm_shift_le (t : ℝ) (x y : X) (s : ℝ) :
    tailNorm (l.shift t x) (l.shift t y) s ≤ tailNorm x y s := by
  unfold shift
  split <;> exact Ray.tailNorm_flow_le ..

lemma tailNorm_shift_shift {x y : X} (hx : x ∈ l.parallel) (hy : y ∈ l.parallel)
    (t s : ℝ) :
    tailNorm (l.shift t x) (l.shift t y) s = tailNorm x y s := by
  apply le_antisymm (l.tailNorm_shift_le ..)
  simpa only [← l.shift_add hx, ← l.shift_add hy, add_neg_cancel, shift_zero] using
    l.tailNorm_shift_le (-t) (l.shift t x) (l.shift t y) s

lemma tailNorm_shift (t : ℝ) (x : X) (s : ℝ) :
    tailNorm x (l.shift t x) s = tailNorm (l 0) (l t) s := by
  rw [show l t = l.shift t (l 0) by rw [shift_line, zero_add]]
  unfold shift
  split <;> exact Ray.tailNorm_flow_eq ..

end Line

end OAI.NumberTheory.Transcendence.Schanuel.CAT
