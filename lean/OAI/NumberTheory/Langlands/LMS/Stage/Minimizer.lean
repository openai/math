module

public import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorLine
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Stage optimizer symmetry, centering, parallelism

A state of height zero gives, via HN support, a one-sided
bound on pairing with the minimizer. Applied to scalars,
this determines rank, hence centering (by generic purity).
Applied to opposite anchors, this gives parallelism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit}

variable [JTheory.{0}] (S : Stage C n) {r : RefSpec V} {A B : Row C}

theorem cost_act (e : Row.Iso A B) (z : S.Refs r A) (x : S.G A) :
    S.cost r (fun i => (S.sys _).act e (z i)) (S.G.act e x) = S.cost r z x := by
  rw [S.cost_eq, S.cost_eq]
  simp_rw [S.J_eq, Height.h, S.ht.d_act]
  simp_rw [(S.sun _).laws.J_act]

theorem obj_act (e : Row.Iso A B) (z : S.Refs r A) (x : S.G A) :
    obj (S.cost r (fun i => (S.sys _).act e (z i))) (S.G.act e x) = obj (S.cost r z) x := by
  have h : dist (S.G.act e x) 0 = dist x 0 := by
    rw [← S.G.act_zero e, S.G.dist_act]
  rw [obj, obj, S.cost_act, h]

variable [HaveHeight.{0,0}] (hr : r.Valid n)
include hr

theorem act_minimizer (e : Row.Iso A B) (z : S.Refs r A) :
    S.G.act e (S.minimizer r z) =
      S.minimizer r (fun i => (S.sys _).act e (z i)) := by
  apply (S.isHN hr _).unique
  generalize S.minimizer r (fun i => (S.sys _).act e (z i)) = x
  rw [S.obj_act, ← S.G.act_act_symm e x, S.obj_act]
  exact (S.isHN hr z).min _

theorem support_clear (z : S.Refs r A) (x : S.G A) (hx : S.ht.h x = 0) :
    ∑ i, r.w i * S.J _ x (z i) ≤ S.J .gen x (S.minimizer r z) := by
  have h := (S.isHN hr z).support x
  rw [S.cost_eq, hx, zero_sub, EReal.coe_neg, EReal.neg_le_neg_iff,
    EReal.coe_le_coe_iff, ← S.J_gen] at h
  exact h

theorem rk_minimizer (z : S.Refs r A) :
    rk (S.minimizer r z) = ∑ i, r.w i * rk (z i) := by
  have k (p) (t) (x : S.sys p A) : S.J p (shift 0 t) x = t * rk x := by
    rw [S.J_eq, (S.sun p).laws.J_shift_left, (S.sun p).laws.J_zero_left, zero_add]
  have h (t : ℝ) : t * (∑ i, r.w i * rk (z i)) ≤ t * rk (S.minimizer r z) := by
    have hh := S.support_clear hr z (shift 0 t) (by rw [S.h_shift, S.h_zero])
    simp_rw [k] at hh
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ => mul_left_comm t _ _).trans_le hh
  linarith [h 1, h (-1)]

theorem centered_minimizer (z : S.Refs r A)
    (hz : ∀ i, (S.sys _).Centered (z i)) : S.G.Centered (S.minimizer r z) := by
  rw [S.G.centered_iff_rk, S.rk_minimizer hr]
  exact Finset.sum_eq_zero fun i _ => by rw [(hz i).rk_eq, mul_zero]

theorem parallel_minimizer (a : S.Anchor K) {U : Lab K}
    (z : S.Refs r (a.reg.row U)) (hz : ∀ i, a.Parallel _ (z i)) :
    a.Parallel .gen (S.minimizer r z) := by
  apply le_antisymm (a.J_pair_nonpos .gen _)
  have h (t) := S.support_clear hr z (a.D U t) (by rw [Height.h, a.d, neg_zero])
  apply le_trans _ (add_le_add (h 1) (h (-1)))
  rw [← Finset.sum_add_distrib]
  apply ge_of_eq
  exact Finset.sum_eq_zero fun i _ => by
    rw [← mul_add, (show _ + _ = (0:ℝ) from hz i), mul_zero]

end OAI.NumberTheory.Langlands.LMS.Stage
