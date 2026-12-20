module
public import OAI.NumberTheory.ShaFiniteness.FS.Board

/-!
# Radial subdivision calibrates rates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

namespace Stamp

/-- Binary radial split. -/
structure Bifurcates (s t u : Stamp) : Prop where
  left : s.a = t.a
  mid : t.b = u.a
  right : u.b = s.b
  thick_l : t.t = s.t
  thick_r : u.t = s.t

namespace Bifurcates

variable {s t u : Stamp} (h : Bifurcates s t u)
include h

lemma lower : t ≤ s :=
  ⟨Band.subset_iff.mpr ⟨h.left.le, by rw [h.mid,← h.right]; exact u.lt.le⟩, h.thick_l.le⟩

lemma upper : u ≤ s :=
  ⟨Band.subset_iff.mpr ⟨by rw [h.left,← h.mid]; exact t.lt.le, h.right.le⟩, h.thick_r.le⟩

lemma width : s.width = t.width + u.width := by
  unfold Stamp.width Band.ell
  rw [Real.log_div s.pos'.ne' s.pos.ne', Real.log_div t.pos'.ne' t.pos.ne',
    Real.log_div u.pos'.ne' u.pos.ne', h.left,h.mid,h.right,h.thick_l,h.thick_r]
  ring

lemma nu : s.nu = t.nu + u.nu := by
  unfold Stamp.nu; rw [h.left,h.mid,h.right,h.thick_l,h.thick_r]; ring

end Bifurcates

lemma bisect (s : Stamp) :
    ∃ t u : Stamp, Bifurcates s t u ∧ t.toBand.mu = s.toBand.mu/2 ∧ u.toBand.mu = s.toBand.mu/2 := by
  let r := (s.a⁻¹ + s.b⁻¹) / 2
  have a := s.pos; have b := s.pos'
  have h : s.b⁻¹ < s.a⁻¹ := (inv_lt_inv₀ b a).mpr s.lt
  have r0 : 0 < r := by unfold r; positivity
  have v : 0 < r⁻¹ := inv_pos.mpr r0
  have lo : s.a < r⁻¹ := (inv_lt_inv₀ v a).mp (by rw [inv_inv]; unfold r; linarith)
  have hi : r⁻¹ < s.b := (inv_lt_inv₀ b v).mp (by rw [inv_inv]; unfold r; linarith)
  refine ⟨⟨⟨s.a,r⁻¹,a,lo⟩, s.t,s.t_pos, hi.le.trans s.b_le⟩,
    ⟨⟨r⁻¹,s.b,v,hi⟩, s.t,s.t_pos, s.b_le.trans (mul_le_mul_of_nonneg_left lo.le (by norm_num))⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩ <;> simp [Band.mu,r] <;> ring

end Stamp
end OAI.NumberTheory.RankCircuits.Square

namespace OAI.NumberTheory.ShaFiniteness.Board

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound]

lemma calibrate (P : ∀ s, Board D W s) (X : ∀ s, (P s).obj.Cut) (r : ℝ)
    (st : ∀ s, (P s).Stable (X s)) (l : ∀ s, len (X s) = s.width * r)
    (pair : ∀ {s t u}, Stamp.Bifurcates s t u → ∀ v,
      (P s).rate v (X s) = (P t).rate v (X t) + (P u).rate v (X u)) (s) :
    (P s).Cal (X s) := by
  refine ⟨st s, ?_⟩
  intro v
  let f (s : Stamp) := |(P s).rate v (X s) - s.nu * r|
  have estimate (s : Stamp) (n : ℕ) : f s * 2^n ≤ s.toBand.mu * (s.width * r) := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,mul_one, ← l s]
      obtain ⟨a,b⟩ := (P s).rate_bounds v (st s)
      unfold f Band.mu
      rw [← s.rate_mul,mul_assoc, ← l s, abs_le]
      rw [div_eq_mul_inv] at a b
      constructor
      · linarith [mul_le_mul_of_nonneg_right s.rate_le_inv_a (len_nonneg (X s))]
      · linarith [mul_le_mul_of_nonneg_right s.inv_b_le_rate (len_nonneg (X s))]
    | succ n ih =>
      obtain ⟨t,u,h,i,j⟩ := s.bisect
      have e : f s ≤ f t + f u := by
        unfold f
        rw [pair h,h.nu,add_mul, add_sub_add_comm]; exact abs_add_le _ _
      have b := add_le_add (ih t) (ih u)
      rw [i,j] at b
      apply (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (2:ℝ)^_)).trans
      rw [pow_succ,h.width]
      linarith
  rw [l, ← mul_assoc, s.rate_mul, ← sub_eq_zero, ← abs_eq_zero]
  by_contra h
  have p : 0 < f s := (abs_nonneg _).lt_of_ne (Ne.symm h)
  obtain ⟨n,b⟩ := pow_unbounded_of_one_lt (s.toBand.mu * (s.width * r) / f s) one_lt_two
  exact ((div_lt_iff₀' p).mp b).not_ge (estimate s n)

end OAI.NumberTheory.ShaFiniteness.Board
