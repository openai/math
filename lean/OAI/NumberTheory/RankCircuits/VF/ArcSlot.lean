/- Extracted for OAI.NumberTheory.EllipticRank from Recenter. -/
module
public import OAI.NumberTheory.RankCircuits.Square.Stamp
public import OAI.NumberTheory.RankCircuits.VF.Spiral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth Square

set_option synthInstance.maxSize 4096

variable {p : HPrime} {x : ℝˢ}
variable {a b : ℝˢ}

lemma slot_exists (ha : 0 < a) (ab : a < b) (short : b ≤ 2*a) (tx : 0 < x) :
    ∃ s : Slot, s.a = a ∧ s.b = b ∧ s.t = x := by
  refine ⟨Slot.mk (HB.mk a b ha ab) x tx (by simpa), ?_⟩
  simp [Slot.a, Slot.b]

lemma SliceOK.share_mod (r : SliceOK p a b) (g : Scale) :
    g.Mod (share p a b) := by trop only [r.share_nonneg,r.share_le]

lemma slot_slice (p : HPrime) (s : Slot) : SliceOK p s.a s.b :=
  ⟨s.a_pos,s.lt.le,s.b_le.trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left p.num_two_le s.a_pos.le)⟩

lemma slot_share (p : HPrime) (s : Slot) : s.t * p.log * share p s.a s.b = s.mu := by
  have e : hlog (s.b/s.a) = s.ell := by standardize; rfl
  rw [share,e,mul_assoc,mul_div_cancel₀ _ p.log_pos.ne']
  rfl

end OAI.NumberTheory.RankCircuits.VF
