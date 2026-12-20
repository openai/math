/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Tax

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

/-- Flight criterion: `Tax` and actual test on lattices with pen. -/
@[internal] def Visa (s : Slot) (a b : Mode) (A : z.localMat p) : Prop :=
  z.Tax a b A ∧ ∃ r, z.Note s r A ∧ r.Sends (z.berth s a) (z.berth s b)

theorem permits_exist : ∃ F : z.Passports, ∀ (s : Slot) (p) (a b : Mode) (A : z.localMat p),
    (★(F s p a b A) : Prop) ↔ z.Visa s a b A := by
  standardize; exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

def permits := Classical.choose z.permits_exist

lemma permits_spec (s : Slot) (p) (a b : Mode) (A : z.localMat p) :
    (★[F := z.permits](F s p a b A) : Prop) ↔ z.Visa s a b A :=
  Classical.choose_spec z.permits_exist s p a b A
variable {s t : Slot} {A B : z.localMat p} {r q : z.Pen p}

variable {a b d : Mode} {z}

lemma Visa.sends (h : z.Visa s a b A) (n : z.Note s r A) :
    r.Sends (z.berth s a) (z.berth s b) := by
  obtain ⟨q,m,k⟩ := h.2
  intro c x hx
  have e := (n.agree m (z.berth s a)).to (z.ghost_le s b) hx
  rw [Rod.sub_hit] at e
  simpa only [sub_add_cancel] using e.add (k hx)

lemma Visa.le (h : z.Visa (p := p) s a b 1) : z.berth (p := p) s a ≤ z.berth s b :=
  Rod.sends_one.mp (h.sends (z.note_one s))

lemma zero_sends (K L : z.soil p) : (0 : z.Pen p).Sends K L := by
  intro _ _ _; rw [Rod.zero_hit]; simp

lemma Visa.add (h : z.Visa s a b A) (k : z.Visa s a b B) : z.Visa s a b (A+B) :=
  let ⟨u,_,n,r⟩ := h
  let ⟨v,_,m,t⟩ := k
  ⟨u.add v,_,n.add m,r.add t⟩

lemma Visa.mul (h : z.Visa s b d A) (k : z.Visa s a b B) : z.Visa s a d (A*B) :=
  let ⟨u,_,n,r⟩ := h
  let ⟨v,_,m,t⟩ := k
  ⟨u.mul v,_,n.mul m,r.mul t⟩

lemma Visa.neg (h : z.Visa s a b A) : z.Visa s a b (-A) := by
  obtain ⟨u,r,n,k⟩ := h
  refine ⟨u.neg,0-r, ?_,(zero_sends ..).sub k⟩
  rw [show -A = 0-A by standardize; simp]
  exact (z.note_zero s).sub n

lemma Visa.mono (h : z.Visa s a b A) (l : t ≤ s) : z.Visa t a b A := by
  obtain ⟨u,r,n,k⟩ := h
  refine ⟨u,r,n.mono l,?_⟩
  rw [← z.berth_pad l,← z.berth_pad l]
  exact (k.to le_sup_left).sup ((z.ghost_sends r t).to le_sup_right)

variable (z)

lemma visa_zero (s p a b) : z.Visa (p := p) s a b 0 :=
  ⟨z.tax_zero ..,0,z.note_zero s,zero_sends ..⟩

lemma visa_one (l : b.shift ≤ a.shift) (le : z.berth (p := p) s a ≤ z.berth s b) :
    z.Visa (p := p) s a b 1 :=
  ⟨z.tax_ok (z.integralMsg_one p) l,1,z.note_one s,Rod.sends_one.mpr le⟩

lemma visa_ok (int : z.OkLocal A) (co : b.IsSep ∨ z.Coherent A)
    (e : a.shape ≤ b.shape) (l : b.shift ≤ a.shift) (s) :
    z.Visa s a b A := by
  have n := z.note_poem s A
  refine ⟨z.tax_ok int l, _,n, ?_⟩
  rw [← Rod.pull_iff]
  exact (z.berth_shape e l s).trans (n.stable b int co).pull

lemma visa_twist (s p a e) : z.Visa s a (a.twist e) (z.vertical p (z.powMat p e)) := by
  refine ⟨z.tax_twist ..,_,z.note_nib .., ?_⟩
  rw [berth_twist,nib_p]
  exact Rod.into ..

lemma visa_shape (e : a.shape ≤ b.shape) (l : b.shift ≤ a.shift) (s p) :
    z.Visa (p := p) s a b 1 :=
  z.visa_one l (z.berth_shape e l s)

lemma visa_sep (s p) :
    z.Visa (p := p) s (Mode.sep.twist (z.sepBill s p)) .canon 1 :=
  z.visa_one (by simp; standardize; positivity) (z.berth_sep s)

lemma visa_ratio (s p) :
    z.Visa (p := p) s (Mode.ratio.twist (z.ratioBill s)) .sep 1 :=
  z.visa_one (by simp; standardize; positivity) (z.berth_ratio s)

end Params
end OAI.NumberTheory.RankCircuits.Square
