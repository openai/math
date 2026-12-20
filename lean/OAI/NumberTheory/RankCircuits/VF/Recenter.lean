/- Changed for OAI.NumberTheory.EllipticRank: extract ArcSlot. -/
module
public import OAI.NumberTheory.RankCircuits.VF.Inspection
public import OAI.NumberTheory.RankCircuits.VF.ArcSlot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

variable {z : Archive} {p : HPrime} {s t : Slot} {x y h : ℝˢ}
variable {a b : ℝˢ}

namespace Inspection

lemma recenter (i : Inspection z p h) (rx : Regular x)
    (r : SliceOK p a b) (short : b ≤ 2*a) (w : ¬gS.Tiny (share p a b)) :
    ∃ k : ℤˢ, ∃ s : Slot,
      s.a = a*p.num^k ∧ s.b = b*p.num^k ∧ s.Good pin ∧ gS.Mod s.mu ∧
      x + h * s.b = s.t * p.log ∧
      s.mu =ₐ[gS.v] x * share p a b := by
  have lt : a < b := by
    refine lt_of_le_of_ne r.2.1 ?_
    rintro rfl
    have e : hlog 1 = 0 := by standardize; simp
    exact w (by rw [share,div_self r.1.ne', e, zero_div]; trop)
  obtain ⟨k,pos,lo,hi⟩ := slide p r.pos (show 0 < pin.v⁻¹ by trop)
  obtain ⟨s,left,right,t⟩ := slot_exists (mul_pos r.1 pos)
    (mul_lt_mul_of_pos_right lt pos)
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right short pos.le)
    (div_pos (add_pos_of_pos_of_nonneg rx.1
      (mul_nonneg i.nonneg (mul_pos r.pos pos).le)) i.log.1)
  rw [← right] at lo hi t
  have scale : share p s.a s.b = share p a b := by
    rw [share,left,right,mul_div_mul_right _ _ pos.ne']; rfl
  have bill : x + h*s.b = s.t*p.log := by rw [t,div_mul_cancel₀ _ i.log.1.ne']
  have frac := slot_share p s
  rw [scale,← bill] at frac
  have f : gS.Tiny s.b ∧ pin.Mod s.b⁻¹ := by trop only [lo,hi,i.num]
  have rt : Regular s.t := by
    rw [t]
    trop -triggers only [f,i.depth,i.log,rx]
  have rm : Regular s.mu := by
    rw [← frac]
    trop -triggers only [f,i.depth,rx,w,r.share_nonneg,r.share_mod gS]
  refine ⟨k,s,left,right,?_,rm.2.1,bill,?_⟩
  · trop only [rm,rt,f]
  rw [← frac,add_mul, AlmostEq, add_sub_cancel_left]
  trop -triggers only [f,i.depth,r.share_mod gS]

end Inspection
end OAI.NumberTheory.RankCircuits.VF
