module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Coordinates
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Floor

/-! # Recursion on long chords -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG

def Seg.width (s : Seg) : ℚ := s.r.1 - s.l.1

theorem Seg.pos (s : Seg) : 0 < s.width := sub_pos.mpr s.h
theorem Seg.left (s : Seg) : s.L.width = s.width/2 := by simp [width,mid]; ring
theorem Seg.right (s : Seg) : s.R.width = s.width/2 := by simp [width,mid]; ring

structure Mesh where
  size : ℚ
  pos : 0 < size

namespace Mesh
variable (d : Mesh) (s : Seg)

def near : Prop := s.width ≤ d.size

theorem left (h : d.near s) : d.near s.L := by
  unfold near at *
  rw [s.left]
  linarith [d.pos]
theorem right (h : d.near s) : d.near s.R := by
  unfold near at *
  rw [s.right]
  linarith [d.pos]

def rank : ℕ := ⌊2*s.width / d.size⌋₊

theorem lowers (h : ¬ d.near s) (t : Seg) (w : t.width = s.width/2) :
    d.rank t < d.rank s := by
  have a : 0 ≤ 2*t.width / d.size :=
    div_nonneg (mul_nonneg (by norm_num) t.pos.le) d.pos.le
  apply Nat.le_floor
  rw [Nat.cast_succ]
  refine (add_le_add_left (Nat.floor_le a) _).trans ?_
  rw [w,div_add_one d.pos.ne']
  apply div_le_div_of_nonneg_right _ d.pos.le
  unfold near at h
  linarith


/-- Fill long segments recursively. -/
theorem fill {X : Seg → Type*} (base : ∀ s, d.near s → X s)
    (grow : ∀ s, ¬d.near s → X s.L → X s.R → X s) :
    ∃ y : ∀ s, X s, (∀ s (h : d.near s), y s = base s h) ∧
      ∀ s (h : ¬ d.near s), y s = grow s h (y s.L) (y s.R) := by
  classical
  let y := (measure d.rank).wf.fix (C := X) fun s f =>
    if h : d.near s then base s h else
      grow s h (f _ (d.lowers s h _ s.left)) (f _ (d.lowers s h _ s.right))
  refine ⟨y,fun s h => ?_,fun s h => ?_⟩
  · unfold y
    rw [WellFounded.fix_eq,dite_eq_left h]
  · unfold y
    rw [WellFounded.fix_eq,dite_eq_right h]

theorem induction {P : Seg → Prop} (base : ∀ s, d.near s → P s)
    (grow : ∀ s, ¬d.near s → P s.L → P s.R → P s) : P s :=
  (measure d.rank).wf.induction s fun s ih =>
    (em (d.near s)).elim (base s)
      fun h => grow s h (ih _ (d.lowers s h _ s.left)) (ih _ (d.lowers s h _ s.right))

end Mesh
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
