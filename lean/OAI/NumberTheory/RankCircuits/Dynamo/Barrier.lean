module
public import OAI.NumberTheory.RankCircuits.Dynamo.Wiring

/-!
Survival-time bound (the unperturbed edge weights).
The downward-weighted walk favors smaller j; an increasing
concave parabola pays for traversing one gate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Spec

namespace Term

open scoped Classical

def cap (B D : ℕ) : ℝ := 2 * ((D:ℝ) + 1) * (B:ℝ)^2

def parab (B D : ℕ) (a : List Bool) (j : ℝ) : ℝ :=
  2 * (((D:ℝ) - a.length) * (B:ℝ)^2 + ((B:ℝ)^2 - ((B:ℝ)-j)^2))

def barrier (e : Term) (B D : ℕ) (v : Site) : ℝ :=
  if e.On v then parab B D v.key v.j else 0

variable {e : Term} {B D : ℕ} {w C : ℝ} {a : List Bool} {v : Site}

namespace OK
variable (h : e.OK B w D C)
include h

private theorem parab_nonneg (l : e.live a) {j : ℕ} (jle : j ≤ (e.gate a).k) :
    0 ≤ parab B D a j := by
  cash [h.depth l, (h.gate l).cap] unfold [parab]

theorem barrier_bounds (v : Site) : 0 ≤ e.barrier B D v ∧ e.barrier B D v ≤ cap B D := by
  unfold barrier
  split
  · rename_i t
    exact ⟨h.parab_nonneg t.1 t.2.2.le, by cash unfold [parab,cap]⟩
  · exact ⟨le_rfl,by unfold cap; positivity⟩


private theorem end_bound (l : e.live a) {j : ℕ} (jle : j ≤ (e.gate a).k) (b) :
    e.barrier B D (e.endpt a b) ≤ parab B D a j := by
  unfold barrier
  split
  · rename_i t
    unfold endpt
    split
    · rename_i ign
      rw [endpt,ite_eq_left ign] at t
      exact (e.inlet_off t).elim
    simp only [parab,output,List.length_append,List.length_singleton]
    cash [(h.gate l).cap]
  · exact h.parab_nonneg l jle

private theorem arc_bound (l : e.live a) {j : ℕ} (jle : j ≤ (e.gate a).k) :
    e.barrier B D (e.arc a j) ≤ parab B D a j := by
  unfold arc
  split
  · exact h.end_bound l jle _
  split
  · exact h.end_bound l jle _
  rw [barrier,ite_eq_left]
  simp only [On]
  exact ⟨l,by omega,by omega⟩

omit h in
private theorem reldifference (x y z J : ℝ)
    (px : y ≤ x) (q : x+y=1) (j : J ≤ z) (s : ℝ) :
    x * (2*(s + (z^2 - (z-(J-1))^2))) +
    y * (2*(s + (z^2 - (z-(J+1))^2))) + 2 ≤
    2*(s + (z^2 - (z-J)^2)) := by cash [(x-y)*(z-J)]


theorem barrier_step (t : e.On v) (w0 : 0 < w) :
    (e.dist 0 v).avg
      (e.barrier B D (e.prev v)) (e.barrier B D (e.next v)) (e.barrier B D (e.back v))
      + 2 ≤ e.barrier B D v := by
  obtain ⟨p,q,_,s⟩ := (e.dist 0 v).spec
  obtain ⟨c,l⟩ := h.forward t w0
  rw [Distribution.avg,c,zero_mul,add_zero]
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h.arc_bound t.1 ((Nat.sub_le _ 1).trans t.2.2.le)) p)
    (mul_le_mul_of_nonneg_left (h.arc_bound t.1 (Nat.succ_le_of_lt t.2.2)) q)) le_rfl) ?_
  rw [barrier, ite_eq_left t, Nat.cast_succ, Nat.cast_sub t.2.1, Nat.cast_one]
  rw [c,add_zero] at s
  exact reldifference _ _ B v.j l s (by exact_mod_cast (t.2.2.le.trans (h.gate t.1).cap)) _

end OK
end Term
end OAI.NumberTheory.RankCircuits.Dynamo.Spec
