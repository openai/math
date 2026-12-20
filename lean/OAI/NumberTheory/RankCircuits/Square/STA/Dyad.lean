/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.MaskPole

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)

private theorem thicken {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    ∃ y, x ≤ y ∧ y ≤ 2*x ∧ ∃ k : ℕ, ⌈n*y⌉₊ = 2^k := by
  rcases le_total (n*x) 1 with h|h
  · refine ⟨x,le_rfl,by linarith,0,?_⟩
    simpa [Nat.ceil_eq_iff] using And.intro (mul_pos hn hx) h
  obtain ⟨k,l,r⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ)<2)
  refine ⟨2^(k+1)/n,(le_div_iff₀' hn).mpr r.le,(div_le_iff₀' hn).mpr ?_,k+1,?_⟩
  · rw [pow_succ]; linarith
  · rw [mul_div_cancel₀ _ hn.ne']
    simpa using Nat.ceil_natCast (R := ℝ) (2^(k+1))

theorem dyad_above (s : Slot) : ∃ t, s ≤ t ∧ t.I = s.I ∧ t.t ≤ 2*s.t ∧ z.Dyad t := by
  have hn : 0 < (z.n : ℝˢ) := by trop
  unfold Dyad
  standardize with hn
  obtain ⟨y,l,u,d⟩ := thicken hn s.t_pos
  exact ⟨⟨s.toBand,y,s.t_pos.trans_le l,s.b_le⟩,⟨by exact fun _ h => h,l⟩,rfl,u,d⟩

theorem dyad_above_cost {s : Slot} (hs : s.Mod z.u) :
    ∃ t, s ≤ t ∧ t.Mod z.u ∧ z.tax t ≤ 4 * z.tax s ∧ z.Dyad t := by
  obtain ⟨t,h,i,j,d⟩ := z.dyad_above s
  refine ⟨t,h,?_,?_,d⟩
  · unfold Slot.Mod Slot.a
    rw [i]; trop
  have e : z.tax t = (t.t / s.t)^2 * z.tax s := by
    unfold tax Slot.self Slot.nu Slot.a Slot.b Slot.ell
    rw [i]; field_simp [s.t_pos.ne']
  rw [e]
  have l : t.t / s.t ≤ 2 := (div_le_iff₀ s.t_pos).mpr j
  apply mul_le_mul_of_nonneg_right _ (by trop)
  exact (pow_le_pow_left₀ (by trop) l 2).trans (by norm_num)

end Station
end OAI.NumberTheory.RankCircuits.Square
