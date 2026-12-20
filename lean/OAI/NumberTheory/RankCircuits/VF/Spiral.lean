/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Square.HPrime
public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.Lens.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth

set_option synthInstance.maxSize 4096

/-- Arc fitting a shell for p. -/
def SliceOK (p : HPrime) (a b : ℝˢ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ a*p.num

@[internal] def share (p : HPrime) (a b : ℝˢ) := hlog (b/a) / p.log

namespace SliceOK
variable {p : HPrime} {a b c : ℝˢ}

theorem pos (r : SliceOK p a b) : 0 < b := r.1.trans_le r.2.1

theorem left (r : SliceOK p a c) (e : a ≤ b) (f : b ≤ c) : SliceOK p a b :=
  ⟨r.1,e,f.trans r.2.2⟩

theorem right (r : SliceOK p a c) (e : a ≤ b) (f : b ≤ c) : SliceOK p b c :=
  ⟨r.1.trans_le e,f,r.2.2.trans (mul_le_mul_of_nonneg_right e p.num_pos.le)⟩

theorem shell (p : HPrime) (h : 0 < a) : SliceOK p a (a*p.num) := by
  exact ⟨h, le_mul_of_one_le_right h.le (by trop), le_rfl⟩

theorem compl (r : SliceOK p a b) : SliceOK p b (a*p.num) :=
  (shell p r.1).right r.2.1 r.2.2

theorem mul (r : SliceOK p a b) (h : 0 < c) : SliceOK p (a*c) (b*c) :=
  ⟨mul_pos r.1 h,mul_le_mul_of_nonneg_right r.2.1 h.le,by
    rw [mul_right_comm a]; exact mul_le_mul_of_nonneg_right r.2.2 h.le⟩

theorem share_nonneg (r : SliceOK p a b) : 0 ≤ share p a b := by
  have h := (one_le_div r.1).mpr r.2.1
  refine div_nonneg ?_ p.log_pos.le
  standardize with h
  exact Real.log_nonneg h

theorem add (r : SliceOK p a c) (h : 0 < b) :
    share p a b + share p b c = share p a c := by
  have ha := r.1
  have hc := r.pos
  unfold share
  rw [← add_div]
  congr 1
  standardize with h ha hc
  rw [Real.log_div h.ne' ha.ne',Real.log_div hc.ne' h.ne',Real.log_div hc.ne' ha.ne']
  ring

theorem share_shell (p : HPrime) (h : 0 < a) : share p a (a*p.num) = 1 := by
  unfold share
  rw [mul_div_cancel_left₀ _ h.ne']
  exact div_self p.log_pos.ne'

theorem share_le (r : SliceOK p a b) : share p a b ≤ 1 := by
  rw [← share_shell p r.1, ← (shell p r.1).add r.pos]
  exact le_add_of_nonneg_right r.compl.share_nonneg

end SliceOK

theorem slide (p : HPrime) {a b : ℝˢ} (ha : 0 < a) (hb : 0 < b) :
    ∃ k : ℤˢ, 0 < p.num ^ k ∧ a*p.num^k ≤ b ∧ b ≤ a*p.num^k*p.num := by
  have q : 1 < p.num := by trop
  standardize with q ha hb
  obtain ⟨k,l,u⟩ := exists_mem_Ico_zpow (div_pos hb ha) q
  refine ⟨k,by positivity,(le_div_iff₀' ha).mp l,?_⟩
  rw [zpow_add_one₀ (by positivity)] at u
  rw [mul_assoc]; exact (div_le_iff₀' ha).mp u.le

variable {G g : Scale}

/-- A subadditive cost majorized on short arcs. -/
lemma spiral {p : HPrime} (num : g.Mod p.num) (gg : g ≤ G)
    {f : ℝˢ → ℝˢ → G.R} (lf : Legal f) {slope : ℝˢ} (m : G.Mod slope)
    (subadd : ∀ a b c, SliceOK p a c → a ≤ b → b ≤ c → f a c ≤ f a b + f b c)
    (short : ∀ a b, SliceOK p a b → b ≤ 2*a →
      (f a b).val ≤ₐ[g.v] slope * share p a b)
    {a b : ℝˢ} (r : SliceOK p a b) :
    (f a b).val ≤ₐ[g.v] slope * share p a b := by

  let s x y := min 1 (max 0 (share p x y))
  have se {x y} (h : SliceOK p x y) : s x y = share p x y := by
    unfold s; rw [max_eq_right h.share_nonneg, min_eq_right h.share_le]
  have ms (x y) : G.Mod (slope * s x y) := m.mul (by unfold s; trop)
  let F x y := f x y - G.res (slope * s x y)
  have e {x y} (h : SliceOK p x y) :
      (F x y).val =ₐ[g.v] (f x y).val - slope * share p x y := by
    rw [← se h]
    unfold F
    rtrop only [ms x y,gg]
  have rr {x y : ℝˢ} (hx : 1 ≤ x) (xy : x ≤ y) (hy : y ≤ b/a) :
      a ≤ a*x ∧ a*x ≤ a*y ∧ a*y ≤ b :=
    ⟨le_mul_of_one_le_right r.1.le hx, mul_le_mul_of_nonneg_left xy r.1.le,
      (le_div_iff₀' r.1).mp hy⟩
  have hb := (one_le_div r.1).mpr r.2.1
  have mb : g.Mod (b/a - 1) := by
    trop only [hb,(div_le_iff₀' r.1).mpr r.2.2,num]
  suffices (F (a*1) (a*(b/a))).val ≤ₐ[g.v] 0 by
    rw [mul_one,mul_div_cancel₀ _ r.1.ne'] at this
    trop only [this, e r]
  refine telescope_chunk (f := fun x y => F (a*x) (a*y)) gg hb mb zero_lt_one (by trop) ?_ ?_ ?_
  · intro x y hx xy hy
    obtain ⟨l,w,h⟩ := rr hx xy hy
    rw [mul_one]
    have r' := r.left (l.trans w) h
    have r₁ := r'.left l w
    have r₂ := r'.right l w
    have add := congrArg (slope * ·) (r'.add r₁.pos)
    rw [mul_add] at add
    rtrop only [e r',e r₁,e r₂, subadd _ _ _ r' l w,gg,add]
  · intro x y hx xy hy step
    obtain ⟨l,w,h⟩ := rr hx xy hy
    have r' := (r.left (l.trans w) h).right l w
    have h₂ : a*y ≤ 2*(a*x) := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by linarith only [hx,step]) r.1.le
    trop only [short _ _ r' h₂,e r']
  · change Legal (fun y => f _ _ - G.res' _ (ms (a*1) (a*y)))
    legal

end OAI.NumberTheory.RankCircuits.VF
