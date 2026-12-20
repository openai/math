/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Fare
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit
public import OAI.NumberTheory.RankCircuits.Rectangle.Diff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

set_option synthInstance.maxSize 4096
namespace Params
variable (z : Params)

private theorem mdiv (s : Slot) :
    s.t ≤ (s.m z.n : ℝˢ) / z.n ∧ (s.m z.n : ℝˢ) / z.n ≤ s.t + 1/z.n := by
  have hn : 0 < (z.n : ℝˢ) := by trop
  rw [le_div_iff₀ hn, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne', mul_comm s.t]
  exact ⟨(s.m_bounds z.n).1,(s.m_bounds z.n).2.le⟩

@[trop_trigger hintCast] theorem sepBill_le (s : Slot) (p : HPrime) :
    (0 : ℝˢ) ≤ ((z.sepBill s p : ℤˢ) : ℝˢ) ∧
    z.fare p (z.sepBill s p) ≤
      2 * (s.t + 1/z.n) * (z.k.diff p + p.log) := by
  let d : ℕˢ := ★[c := z.k.diff p, l := p.log](⌈c/l⌉₊)
  have hd : (d : ℝˢ) ≤ z.k.diff p / p.log + 1 := by
    have h : 0 ≤ z.k.diff p / p.log := by trop
    standardize with h; exact (Nat.ceil_lt_add_one h).le
  have e : ((z.sepBill s p : ℤˢ) : ℝˢ) = 2 * (s.m z.n : ℝˢ) * d := by standardize; simp
  constructor
  · standardize; positivity
  calc
    _ = 2 * ((s.m z.n : ℝˢ) / z.n) * ((d:ℝˢ) * p.log) := by rw [fare,e]; ring
    _ ≤ _ := by
      have d0 : 0 ≤ (d:ℝˢ) := by standardize; positivity
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (mdiv z s).2 (by norm_num)
      · refine le_trans (mul_le_mul_of_nonneg_right hd p.log_pos.le) ?_
        rw [add_mul, one_mul, div_mul_cancel₀ _ p.log_pos.ne']
      · exact mul_nonneg d0 p.log_pos.le
      · trop

@[trop_trigger hintCast] theorem ratioBill_load (s : Slot) :
    s.t ≤ ((z.ratioBill s : ℤˢ) : ℝˢ) / z.n ∧
    ((z.ratioBill s : ℤˢ) : ℝˢ) / z.n ≤ s.t + 1/z.n := by
  rw [ratioBill, hintCast_hnatCast]
  exact mdiv z s

/-- Sufficient shift gap from any mode into any mode. -/
@[internal,trop_unfold] def toll (s : Slot) (p : HPrime) :=
  z.fare p (z.ratioBill s) + z.fare p (z.sepBill s p)

theorem toll_le {p} (hp : z.Has p) (s : Slot) :
    z.toll s p ≤ₐ[z.G.v] s.t * (2 * z.k.diff p + 3 * p.log) := by
  have b : z.toll s p ≤ s.t * (2 * z.k.diff p + 3 * p.log) +
      1/(z.n:ℝˢ) * (2 * z.k.diff p + 3 * p.log) := by
    rw [toll, fare_eq]
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (z.ratioBill_load s).2 p.log_pos.le)
      (z.sepBill_le s p).2) (le_of_eq (by ring))
  trop [z.log_mod p hp]

/-- Number of turns for a mode gap. -/
@[internal] def gapBill (s : Slot) (p : HPrime) (m n : Mode) :=
  z.step p (z.toll s p + z.fare p n.shift - z.fare p m.shift)

@[trop_trigger hintCast] theorem gapBill_fare (s : Slot) (p : HPrime) (m n : Mode) :
    (0 : ℝˢ) ≤ ((z.gapBill s p m n : ℤˢ) : ℝˢ) ∧
    z.toll s p + z.fare p n.shift - z.fare p m.shift ≤ z.fare p (z.gapBill s p m n) ∧
    z.fare p (z.gapBill s p m n) ≤
      max (z.toll s p + z.fare p n.shift - z.fare p m.shift) 0 + p.log / z.n :=
  z.fare_step_trigger p _

theorem mod_gapBill {s p m n} (hs : z.Live s) (_hp : z.Has p)
    (hm : z.Valid m) (hn : z.Valid n) :
    z.d.Mod (z.load (z.gapBill s p m n)) := by trop

end Params

namespace Plates
open Params Classical
variable {plain : Bool} (z : Plates plain) [FlightPage z]

theorem sub_toll {s p m n}
    (h : z.toll s p + z.fare p n.shift ≤ z.fare p m.shift) :
    z.Sub s p m n := by
  rw [toll, ← fare_add, ← fare_add, fare_mono] at h
  have e := (z.sub_ratio s p).twist (z.sepBill s p)
  have f := (e.trans (z.sub_sep s p)).twist n.shift
  refine Sub.trans (z.sub_shape ?_ ?_ s p)
    (Sub.trans f (z.sub_shape (by simp; exact n.shape_min) (by simp) s p))
  · simp; exact m.shape_max
  · simpa

theorem sub_gapBill (s p) (m n : Mode) :
    z.Sub s p (m.twist (z.gapBill s p m n)) n := by
  apply sub_toll
  rw [Mode.shift_twist, fare_add, add_comm (z.fare p m.shift), ← sub_le_iff_le_add]
  exact (z.gapBill_fare ..).2.1

end Plates
end OAI.NumberTheory.RankCircuits.Square
