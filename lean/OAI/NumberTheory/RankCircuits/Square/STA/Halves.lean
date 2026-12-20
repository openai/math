/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Transfer
public import OAI.NumberTheory.RankCircuits.Square.WC.BudgetShrink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Slot

structure Halves (s : Slot) (c : ℝˢ) (l r : Slot) : Prop where
  la : l.a = s.a
  lb : l.b = c
  lt : l.t = s.t
  ra : r.a = c
  rb : r.b = s.b
  rt : r.t = s.t

theorem exists_halves {s : Slot} {c} (a : s.a < c) (b : c < s.b) :
    ∃ l r, s.Halves c l r := by
  have pos : 0 < c := s.a_pos.trans a
  let L := HB.mk s.a c s.a_pos a
  let R := HB.mk c s.b pos b
  have hl : L.b ≤ 2 * L.a := by simp [L]; trop
  have hr : R.b ≤ 2 * R.a := by simp [R]; trop
  refine ⟨mk L s.t s.t_pos hl, mk R s.t s.t_pos hr, ?_⟩
  constructor <;> simp [L,R,Slot.a,Slot.b]

namespace Halves
variable {s l r : Slot} {c : ℝˢ} (h : s.Halves c l r)
include h

theorem left : l ≤ s := by
  rw [le_def,HB.subset]
  trop [h.la,h.lb,h.lt,h.ra,h.rb]

theorem right : r ≤ s := by
  rw [le_def,HB.subset]
  trop [h.la,h.lb,h.ra,h.rb,h.rt]

theorem nu : l.nu + r.nu = s.nu := by
  rw [Slot.nu,Slot.nu,Slot.nu,h.la,h.lb,h.ra,h.rb,h.lt,h.rt,
    ← mul_add,sub_add_sub_cancel]

end Halves

private theorem log_part (s t : Slot) :
    hlog (2/t.ell) ≤ hlog (2/s.ell) + s.ell/t.ell/2 := by
  have hs := s.ell_pos
  have ht := t.ell_pos
  generalize s.ell = x, t.ell = y at *
  standardize with hs ht
  have hx : 0 < x/y := div_pos hs ht
  have h := Real.log_le_sub_one_of_pos (show 0 < x/y/2 by positivity)
  have two : (0 : ℝ) < 2 := by norm_num
  rw [Real.log_div hx.ne' two.ne', Real.log_div hs.ne' ht.ne'] at h
  norm_num
  rw [Real.log_div two.ne' ht.ne', Real.log_div two.ne' hs.ne']
  linarith [Real.log_le_sub_one_of_pos two]

private theorem extra {s t : Slot} (h : t ≤ s) : t.nu * (s.ell/t.ell/2) ≤ s.nu := by
  rw [le_def,HB.subset] at h
  calc
    _ ≤ (s.t*t.ell/t.a) * (s.ell/t.ell/2) := by
      apply mul_le_mul_of_nonneg_right _ (by trop)
      exact t.nu_bounds.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.2 t.ell_pos.le) t.a_pos.le)
    _ = s.mu / (2*t.a) := by
      unfold mu
      field_simp [t.ell_pos.ne']
    _ ≤ s.mu / s.b := by
      exact div_le_div_of_nonneg_left s.mu_pos.le s.b_pos (by trop)
    _ ≤ _ := s.nu_bounds.1

theorem self_part {s t : Slot} (h : t ≤ s) :
    t.self ≤ s.t * t.nu * hlog (2/s.ell) + 2 * s.self := by
  have pos : 0 ≤ hlog (2/t.ell) := by
    have q : 1 ≤ 2/t.ell := (le_div_iff₀ t.ell_pos).mpr (by trop)
    standardize with q
    exact Real.log_nonneg q
  calc
    _ ≤ s.t * t.nu * (hlog (2/s.ell) + s.ell/t.ell/2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right ((t.le_def s).mp h).2 t.nu_pos.le)
        (log_part s t) pos (by trop)
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add le_rfl ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (extra h) s.t_pos.le).trans (by trop)

theorem Halves.self_bound {s l r : Slot} {c : ℝˢ} (h : s.Halves c l r) :
    l.self + r.self ≤ 5 * s.self := by
  have k := add_le_add (self_part h.left) (self_part h.right)
  rw [add_add_add_comm, ← add_mul, ← mul_add, h.nu, ← self] at k
  trop -triggers

end Slot
end OAI.NumberTheory.RankCircuits.Square
