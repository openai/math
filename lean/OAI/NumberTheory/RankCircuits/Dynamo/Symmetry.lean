module
public import OAI.NumberTheory.RankCircuits.Dynamo.Wiring

/-!
The perturbed circuit is reversible internally (away from the boundary).

Decompose the weighted adjacency on active vertices as the sum of
`inside` (left-to-right within a gate), `consume` (endpoint consuming child),
and their transposes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Spec.Term
open scoped Classical

private def inside (e : Term) (r : ℝ) (D : ℕ) (v u : Site) :=
  if u.key = v.key ∧ u.j = v.j+1 then
    r ^ (D-v.key.length) * e.right v else 0

private def consume (e : Term) (r : ℝ) (D : ℕ) (v u : Site) :=
  (if u = e.output (v.key ++ [false]) ∧ v.j = 1 then
    r ^ (D-v.key.length) * e.left v else 0) +
  (if u = e.output (v.key ++ [true]) ∧ v.j = (e.gate v.key).k - 1 then
    r ^ (D-v.key.length) * e.right v else 0)

namespace OK

variable {e : Term} {B D : ℕ} {w C : ℝ} {v u : Site}
  (h : e.OK B w D C)
include h

private theorem end_hit (uOn : e.On u) (a b) :
    u = e.endpt a b ↔ u = e.output (a ++ [b]) := by
  unfold endpt
  split
  · rename_i ig
    constructor
    · rintro rfl
      exact (e.inlet_off uOn).elim
    · rintro rfl
      exact (((h.child _ _).mp uOn.1).2 ig).elim
  · rfl


private theorem recvL (r : ℝ) (vOn : e.On v) (uOn : e.On u) :
    (if u = e.prev v then r ^ (D-v.key.length) * e.left v else 0) =
    e.inside r D u v +
    (if u = e.output (v.key ++ [false]) ∧ v.j = 1 then
      r ^ (D-v.key.length) * e.left v else 0) := by
  have vb := vOn.2
  unfold prev inside arc
  by_cases h1 : v.j = 1
  · rw [ite_eq_left (show v.j-1=0 by omega)]
    have ne : ¬ (v.key = u.key ∧ v.j = u.j + 1) := by have := uOn.2; omega
    simp only [h.end_hit uOn, ite_eq_right ne, zero_add, and_iff_left h1]
  rw [ite_eq_right (show v.j-1 ≠ 0 by omega), ite_eq_right (show v.j-1 ≠ (e.gate v.key).k by omega)]
  simp only [h1,and_false,ite_false,add_zero]
  have eq : u = ⟨v.key,v.j-1⟩ ↔ v.key = u.key ∧ v.j = u.j+1 := by
    simp only [Site.ext_iff]
    exact and_congr eq_comm (by omega)
  by_cases hu : u = ⟨v.key,v.j-1⟩
  · rw [ite_eq_left hu,ite_eq_left (eq.mp hu),hu]
    rfl
  · rw [ite_eq_right hu,ite_eq_right (mt eq.mpr hu)]

private theorem recvR (r : ℝ) (vOn : e.On v) (uOn : e.On u) :
    (if u = e.next v then r ^ (D-v.key.length) * e.right v else 0) =
    e.inside r D v u +
    (if u = e.output (v.key ++ [true]) ∧ v.j = (e.gate v.key).k - 1 then
      r ^ (D-v.key.length) * e.right v else 0) := by
  have vb := vOn.2
  unfold next inside arc
  rw [ite_eq_right (Nat.succ_ne_zero v.j)]
  by_cases h1 : v.j = (e.gate v.key).k - 1
  · rw [ite_eq_left (show v.j+1 = (e.gate v.key).k by omega)]
    have ne : ¬ (u.key = v.key ∧ u.j = v.j+1) := by
      rintro ⟨eq,j⟩
      have := uOn.2
      rw [eq] at this
      omega
    simp only [h.end_hit uOn, ite_eq_right ne, zero_add, and_iff_left h1]
  rw [ite_eq_right (show v.j+1 ≠ (e.gate v.key).k by omega)]
  simp only [h1,and_false,ite_false,add_zero,Site.ext_iff]

private theorem recvFeed (r : ℝ) (vOn : e.On v) (u : Site) :
    (if u = e.back v then r ^ (D-v.key.length) * (r * e.feed v) else 0) =
    e.consume r D u v := by
  obtain ⟨a,j⟩ := u
  unfold consume back feed returnEdge
  dsimp only
  set a' := v.key.dropLast
  by_cases ea : a = a'
  · subst a
    have step b (hb : v = e.output (a' ++ [b])) x :
        r ^ (D-v.key.length) * (r * x) = r ^ (D-a'.length) * x := by
      have vl : v.key.length = a'.length + 1 := by
        rw [hb]; simp [output]
      have := h.depth vOn.1
      rw [← mul_assoc, ← pow_succ, show D - v.key.length + 1 = D - a'.length by omega]
    by_cases l : v = e.output (a' ++ [false])
    · have n : v ≠ e.output (a' ++ [true]) := by rw [l]; simp [Site.ext_iff,output]
      simp only [ite_eq_left l, step false l, head, Site.mk.injEq, true_and,
        n, false_and, ite_false, add_zero, and_iff_right l]
      split
      · subst j; rfl
      · rfl
    by_cases t : v = e.output (a' ++ [true])
    · simp only [ite_eq_left t, step true t, tail, Site.mk.injEq, true_and,
        l,false_and, ite_false, zero_add, and_iff_right t]
      split
      · subst j; rfl
      · rfl
    · simp [l,t]
  · have ne b : v ≠ e.output (a ++ [b]) := by
      intro eq
      apply ea
      unfold a'
      rw [eq]
      simp [output]
    simp only [ne, false_and, ite_false, add_zero]
    split_ifs <;> simp_all [head,tail]

variable {r : ℝ}

private theorem decomp (w0 : 0 < w) (r0 : 0 ≤ r) (vOn : e.On v) (uOn : e.On u) :
    e.weight r D v * (e.dist r v).avg
      (if u = e.prev v then 1 else 0)
      (if u = e.next v then 1 else 0)
      (if u = e.back v then 1 else 0) =
    e.inside r D v u + e.inside r D u v + e.consume r D v u + e.consume r D u v := by
  obtain ⟨a,b,c⟩ := h.proportions vOn w0 r0
  rw [weight, Distribution.avg, mul_assoc, mul_add (e.mass r v), mul_add (e.mass r v)]
  simp only [← mul_assoc (e.mass r v), mul_comm (e.mass r v), a, b, c]
  simp only [mul_add, mul_ite, mul_one, mul_zero]
  rw [h.recvL r vOn uOn, h.recvR r vOn uOn, h.recvFeed r vOn]
  unfold consume
  ac_rfl

theorem symmetry (w0 : 0 < w) (r0 : 0 ≤ r) (vOn : e.On v) (uOn : e.On u) :
    e.weight r D v * (e.dist r v).avg
      (if u = e.prev v then 1 else 0)
      (if u = e.next v then 1 else 0)
      (if u = e.back v then 1 else 0) =
    e.weight r D u * (e.dist r u).avg
      (if v = e.prev u then 1 else 0)
      (if v = e.next u then 1 else 0)
      (if v = e.back u then 1 else 0) := by
  rw [h.decomp w0 r0 vOn uOn, h.decomp w0 r0 uOn vOn]
  ac_rfl

end OK
end OAI.NumberTheory.RankCircuits.Dynamo.Spec.Term
