module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! Closed strips with real endpoints. Bisection induction. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Shutter

@[ext] structure Strip where
  lo : ℝ
  hi : ℝ
  ok : lo ≤ hi

namespace Strip

instance : PartialOrder Strip where
  le x y := y.lo ≤ x.lo ∧ x.hi ≤ y.hi
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1,h.2.trans k.2⟩
  le_antisymm _ _ h k := Strip.ext (k.1.antisymm h.1) (h.2.antisymm k.2)

variable (s : Strip)

def width : ℝ := s.hi - s.lo
lemma width_nn : 0 ≤ s.width := sub_nonneg.mpr s.ok

def mid : ℝ := (s.lo + s.hi)/2

lemma lo_mid : s.lo ≤ s.mid := by unfold mid; linarith [s.ok]
lemma mid_hi : s.mid ≤ s.hi := by unfold mid; linarith [s.ok]

def left : Strip := ⟨_,_,s.lo_mid⟩
def right : Strip := ⟨_,_,s.mid_hi⟩

lemma left_le : s.left ≤ s := ⟨le_rfl,s.mid_hi⟩
lemma right_le : s.right ≤ s := ⟨s.lo_mid,le_rfl⟩

@[simp] lemma left_lo : s.left.lo = s.lo := rfl
@[simp] lemma left_hi : s.left.hi = s.mid := rfl
@[simp] lemma right_lo : s.right.lo = s.mid := rfl
@[simp] lemma right_hi : s.right.hi = s.hi := rfl

@[simp] lemma width_left : s.left.width = s.width/2 := by
  simp only [width,left_lo,left_hi,mid]
  linarith

@[simp] lemma width_right : s.right.width = s.width/2 := by
  simp only [width,right_lo,right_hi,mid]
  linarith

lemma bisect {ε : ℝ} (hε : 0 < ε) (p : ∀ t : Strip, t ≤ s → Prop)
    (small : ∀ t (h : t ≤ s), t.width < ε → p t h)
    (step : ∀ t (h : t ≤ s),
      p t.left (t.left_le.trans h) → p t.right (t.right_le.trans h) → p t h) :
    p s le_rfl := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s.width / ε) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hε] at hn
  suffices ∀ t (h : t ≤ s), t.width < 2^n * ε → p t h from this _ le_rfl hn
  clear hn
  induction n with
  | zero => simpa using small
  | succ n ih =>
    intro t h k
    rw [pow_succ] at k
    apply step
    · apply ih; rw [width_left]; linarith
    · apply ih; rw [width_right]; linarith

end OAI.NumberTheory.Langlands.Shutter.Strip
