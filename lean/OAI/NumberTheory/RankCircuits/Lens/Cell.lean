module
public import OAI.NumberTheory.RankCircuits.Square.Stamp
public import OAI.NumberTheory.RankCircuits.Cash.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

namespace Slot

/-- Radial subinterval in the slot, possibly empty. -/
@[internal,trop_unfold] def Cell (s : Slot) (l r : ℝˢ) : Prop := s.a ≤ l ∧ l ≤ r ∧ r ≤ s.b

@[internal] def clip (s : Slot) (x : ℝˢ) : ℝˢ := min s.b (max s.a x)

/-- Length on a radial interval. Arguments clipped. Signed if reversed. -/
@[internal] def muOn (s : Slot) (l r : ℝˢ) : ℝˢ :=
  s.t * (hlog (s.clip r) - hlog (s.clip l))

/-- Horizontal length on a radial interval. Arguments clipped. Signed if reversed. -/
@[internal] def nuOn (s : Slot) (l r : ℝˢ) : ℝˢ :=
  s.t * ((s.clip l)⁻¹ - (s.clip r)⁻¹)

theorem full (s : Slot) : s.Cell s.a s.b := ⟨le_rfl,s.lt.le,le_rfl⟩

@[trop_trigger clip] theorem clip_bounds (s : Slot) (x : ℝˢ) : s.a ≤ s.clip x ∧ s.clip x ≤ s.b :=
  by unfold clip; trop [s.lt]

variable {s : Slot} {l m r : ℝˢ}

theorem clip_fix (h : s.a ≤ l) (e : l ≤ s.b) : s.clip l = l := by unfold clip; cash
theorem Cell.clip_left (c : s.Cell l r) : s.clip l = l := clip_fix c.1 (c.2.1.trans c.2.2)
theorem Cell.clip_right (c : s.Cell l r) : s.clip r = r := clip_fix (c.1.trans c.2.1) c.2.2

theorem Cell.muOn (c : s.Cell l r) : s.muOn l r = s.t * hlog (r/l) := by
  rw [Slot.muOn,c.clip_left,c.clip_right]
  have l0 : 0 < l := by trop
  have r0 : 0 < r := by trop
  standardize with l0 r0
  rw [Real.log_div r0.ne' l0.ne']

theorem Cell.nuOn (c : s.Cell l r) : s.nuOn l r = s.t * (l⁻¹ - r⁻¹) := by
  rw [Slot.nuOn,c.clip_left,c.clip_right]

theorem muOn_full (s : Slot) : s.muOn s.a s.b = s.mu := by
  rw [s.full.muOn,mu]
  standardize
  rfl

theorem nuOn_full (s : Slot) : s.nuOn s.a s.b = s.nu := s.full.nuOn

theorem muOn_add (s : Slot) (l m r : ℝˢ) :
    s.muOn l m + s.muOn m r = s.muOn l r := by cash unfold [muOn]
theorem nuOn_add (s : Slot) (l m r : ℝˢ) :
    s.nuOn l m + s.nuOn m r = s.nuOn l r := by cash unfold [nuOn]

theorem muOn_self (s : Slot) (l : ℝˢ) : s.muOn l l = 0 := by simp [muOn]
theorem nuOn_self (s : Slot) (l : ℝˢ) : s.nuOn l l = 0 := by simp [nuOn]

theorem clip_mono (s : Slot) (h : l ≤ r) : s.clip l ≤ s.clip r := by cash unfold [clip]

theorem muOn_nonneg (s : Slot) (h : l ≤ r) : 0 ≤ s.muOn l r := by
  apply mul_nonneg s.t_pos.le
  have p : 0 < s.clip l := by trop
  have h' := s.clip_mono h
  rw [sub_nonneg]
  standardize with p h'
  exact Real.log_le_log p h'

theorem nuOn_nonneg (s : Slot) (h : l ≤ r) : 0 ≤ s.nuOn l r := by
  apply mul_nonneg s.t_pos.le
  exact sub_nonneg.mpr ((inv_le_inv₀ (by trop) (by trop)).mpr (s.clip_mono h))

private theorem width (p : 0 < l) (q : 0 < r) :
    r - l ≤ r * hlog (r/l) ∧ l * hlog (r/l) ≤ r - l := by
  standardize with p q
  have := Real.one_sub_inv_le_log_of_pos (div_pos q p)
  rw [inv_div] at this
  have := Real.log_le_sub_one_of_pos (div_pos q p)
  constructor <;> cash

theorem Cell.width (c : s.Cell l r) :
    s.t * (r-l) ≤ r * s.muOn l r ∧ l * s.muOn l r ≤ s.t * (r-l) := by
  rw [c.muOn]
  constructor <;> cash [Slot.width (l:=l) (r:=r) (by trop) (by trop), s.t_pos]

theorem Cell.ratio (c : s.Cell l r) :
    l * s.nuOn l r ≤ s.muOn l r ∧ s.muOn l r ≤ r * s.nuOn l r := by
  rw [c.nuOn]
  have l0 : 0 < l := by trop
  have r0 : 0 < r := by trop
  constructor <;> cash [c.width]

theorem Cell.mu_le (c : s.Cell l r) : s.muOn l r ≤ (s.t/s.a) * (r-l) := by
  cash [c.width,c.1,s.a_pos,s.muOn_nonneg c.2.1]

@[trop_trigger muOn] theorem abs_muOn (s : Slot) (l r : ℝˢ) : |s.muOn l r| ≤ s.mu := by
  have bounds (x : ℝˢ) :
      hlog s.a ≤ hlog (s.clip x) ∧ hlog (s.clip x) ≤ hlog s.b := by
    have p := s.a_pos
    have h := s.clip_bounds x
    standardize with p h
    exact ⟨Real.log_le_log p h.1, Real.log_le_log (p.trans_le h.1) h.2⟩
  rw [← muOn_full,muOn,muOn,s.full.clip_left,s.full.clip_right]
  cash [bounds l,bounds r,s.t_pos]

@[trop_trigger nuOn] theorem abs_nuOn (s : Slot) (l r : ℝˢ) : |s.nuOn l r| ≤ s.nu := by
  have bounds (x : ℝˢ) :
      s.b⁻¹ ≤ (s.clip x)⁻¹ ∧ (s.clip x)⁻¹ ≤ s.a⁻¹ := by
    constructor <;> cash [s.clip_bounds x,s.a_pos]
  cash [bounds l,bounds r,s.t_pos] unfold [nuOn,nu]

open scoped Classical in
/-- Restrict to a cell of positive width. Outside valid inputs returns s. -/
@[internal] def trim (s : Slot) (l r : ℝˢ) : Slot :=
  ★(if h : s.a ≤ l ∧ l < r ∧ r ≤ s.b then
      (⟨⟨l,r,s.pos.trans_le h.1,h.2.1⟩,s.t,s.t_pos,
        le_trans h.2.2 (s.b_le.trans (mul_le_mul_of_nonneg_left h.1 (by norm_num)))⟩ : Stamp)
    else s)

theorem trim_t (s : Slot) (l r : ℝˢ) : (s.trim l r).t = s.t := by
  standardize
  split <;> rfl

theorem trim_le (s : Slot) (l r : ℝˢ) : s.trim l r ≤ s := by
  rw [le_def,trim_t,HB.subset]
  refine ⟨?_,le_rfl⟩
  standardize
  split
  · rename_i h; exact ⟨h.1,h.2.2⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem Cell.trim (c : s.Cell l r) (h : l < r) :
    (s.trim l r).a = l ∧ (s.trim l r).b = r := by
  standardize with c h
  rw [dite_eq_left (And.intro c.1 ⟨h,c.2.2⟩)]
  exact ⟨rfl,rfl⟩

theorem Cell.trim_mu (c : s.Cell l r) (h : l < r) :
    (s.trim l r).mu = s.muOn l r := by
  rw [← muOn_full,(full _).muOn,c.muOn,(c.trim h).1,(c.trim h).2,trim_t]

theorem Cell.trim_nu (c : s.Cell l r) (h : l < r) :
    (s.trim l r).nu = s.nuOn l r := by
  rw [nu,c.nuOn,(c.trim h).1,(c.trim h).2,trim_t]

theorem Mod.trim {g : Scale} (hs : s.Mod g) (l r : ℝˢ) :
    (s.trim l r).Mod g := by
  have h := HB.subset.mp ((le_def ..).mp (trim_le s l r)).1
  trop [trim_t s l r,s.b_le]

end Slot
end OAI.NumberTheory.RankCircuits.Square
