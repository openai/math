module

public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Needle
public import OAI.NumberTheory.RankCircuits.DeskTheory.InverseSum

/-!
# Coupon from lens vanishing; asymptotics by PNT
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Filter Topology Real
open DeskTheory.Proof PNT

variable (τ : Stamp)

/-- Primes for which the low slot band scaled up by q lies in
the test slot band. Only a subset is needed. -/
def catches (s : Stamp) : Finset Nat.Primes :=
  primesOC (-log s.a + log τ.a) (-log s.a + (log τ.b - s.ell))

lemma caught {s q} (h : q ∈ catches τ s) :
    τ.a ≤ q.val * s.a ∧ q.val * s.b ≤ τ.b := by
  obtain ⟨lo,hi⟩ := mem_primesOC.mp h
  unfold logp at lo hi
  rw [Band.ell,log_div s.pos'.ne' s.pos.ne'] at hi
  have qp : 0 < (q.val:ℝ) := by exact_mod_cast q.prop.pos
  rw [← log_le_log_iff τ.pos (mul_pos qp s.pos),
      ← log_le_log_iff (mul_pos qp s.pos') τ.pos',
      log_mul qp.ne' s.pos.ne',log_mul qp.ne' s.pos'.ne']
  constructor <;> linarith

def depth (s : Stamp) (q : Nat.Primes) : ℝ :=
  (τ.t-s.t) * log q.val / (q.val*s.b)

def coupon (s : Stamp) : ℝ :=
  ∑ q ∈ catches τ s, depth τ s q

lemma coupon_eq (s : Stamp) :
    s.a * coupon τ s = (s.a / s.b) * (τ.t-s.t) *
      Reciprocal.window (log τ.a) (log τ.b - s.ell) (-log s.a) := by
  rw [coupon, Reciprocal.window, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  unfold depth logp; rw [div_mul_eq_div_div]; ring

variable {M : Menu} (hall : ∀ s, s ∈ M) (W : ℝ)

lemma needle_escape (q : Nat.Primes) :
    ∀ᶠ s in needle hall W, q ∉ catches τ s.val := by
  have h := (needle_a hall W).const_mul (q.val:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds τ.pos)] with s hs using
    fun k => hs.not_ge (caught τ k).1

theorem needle_coupon (pnt : PNT.Basic) :
    Tendsto (fun s : M => s.val.a * coupon τ s.val) (needle hall W) (𝓝 τ.width) := by
  have hw : Tendsto
      (fun s : M => Reciprocal.window (log τ.a) (log τ.b - s.val.ell) (-log s.val.a))
      (needle hall W) (𝓝 τ.ell) := by
    have h := tendsto_const_nhds (x := (0:ℝ)) |>.max
      ((delta_lim.const_sub (log τ.b)).sub_const (log τ.a))
    have e : log τ.b - 0 - log τ.a = τ.ell := by
      rw [Band.ell, log_div τ.pos'.ne' τ.pos.ne', sub_zero]
    rw [e, max_eq_right τ.ell_pos.le] at h
    refine needle_lim hall W h (fun n => ?_)
    simp_rw [ell_label]
    simpa only [label, log_exp,neg_neg] using
      Reciprocal.tendsto_window pnt (log τ.a) (log τ.b - delta n)
  simp_rw [coupon_eq]
  have h := ((needle_ratio hall W).mul ((needle_t hall W).const_sub τ.t)).mul hw
  rw [sub_zero,one_mul] at h
  exact h

end OAI.NumberTheory.ShaFiniteness.Area
