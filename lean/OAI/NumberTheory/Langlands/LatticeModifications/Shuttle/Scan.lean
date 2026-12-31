module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Backward sweeping schedule

Each block of stages descends successively to lower target degrees while
moving ever closer (via positive rational offsets) to a final parameter.
Given two costs per step, we budget in *reverse* order. First finalize the
offset at the end of the block; choose the preceding offset just above it
so the additive cost of the intervening strip is tiny; only then choose
the preceding error budget, accounting for the propagation factor this
particular width difference requires.

Compared to the manuscript's schedule around a continuity point, this
cleaner version requires only right continuity. It is convenient to tie
both the price threshold and the width center linearly to a *single* offset.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-- Sweep schedule with blocks n; "degree" is the lowest degree with
an active error bound. -/
structure Scan (m : ℤ) where
  block : ℕ → ℕ
  mono : Monotone block
  degree : ℕ → ℤ
  max (s) : degree s ≤ m + 1
  start : degree 0 = m + 1
  step {s} (h : degree (s+1) ≤ m) : degree s = degree (s+1) + 1 ∧ block s = block (s+1)
  offset : ℕ → ℚ
  pos (s) : 0 < offset s
  bound (s) : offset s < 1
  dec : StrictAnti offset
  err : ℕ → ℝ
  err_pos (s) : 0 < err s
  last : ℕ → ℕ
  block_last (n) : block (last n) = n
  degree_last (n) : degree (last n) = m + 1 - n
  offset_last (n) : offset (last n) = 1 / (n+2)
  err_last (n) : err (last n) = 1 / (n+2)

namespace Scan

variable {m : ℤ}

lemma last_strict (s : Scan m) : StrictMono s.last :=
  fun _ _ h => s.mono.reflect_lt (by simpa [s.block_last])

/-- The cost recurrence. `strip n x y` is charged at a step within block n
when the new offset is x and the previous offset is y. -/
def Within (s : Scan m) (factor : ℚ → ℝ) (strip : ℕ → ℚ → ℚ → ℝ) : Prop :=
  ∀ t, s.degree (t+1) ≤ m →
    factor (s.offset t - s.offset (t+1)) * s.err t +
    strip (s.block (t+1)) (s.offset (t+1)) (s.offset t) ≤ s.err (t+1)

private def route : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | s+1 => match route s with
    | (n,0) => (n+1,n+1)
    | (n,k+1) => (n,k)

private lemma route_le (s : ℕ) : (route s).2 ≤ (route s).1 := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [route]
    revert ih
    obtain ⟨n,_|k⟩ := route s
    · exact fun _ => le_rfl
    · exact Nat.le_of_succ_le

private lemma reaches (n : ℕ) : ∃ s, route s = (n,0) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨s,e⟩ := ih
    suffices ∀ k t, route t = (n+1,k) → ∃ s, route s = (n+1,0) from
      this (n+1) (s+1) (by rw [route,e])
    intro k
    induction k with
    | zero => exact fun t h => ⟨t,h⟩
    | succ k hi =>
      exact fun t h => hi (t+1) (by rw [route,h])

private def floorB (n : ℕ) : ℚ := 1 / (n+1)

private lemma floor_dec : StrictAnti floorB := by
  intro m n h
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left (by exact_mod_cast h) _)

private structure Slot (n : ℕ) where
  off : ℚ
  lower : floorB (n+1) ≤ off
  upper : off < floorB n
  err : ℝ
  pos : 0 < err

private noncomputable def tail (n : ℕ) : Slot n :=
  ⟨_,le_rfl,floor_dec (Nat.lt_succ_self n), 1/(n+2), by positivity⟩

/-- Arrange the cost recurrence across successive sweeps. -/
theorem exists_within (m : ℤ) (factor : ℚ → ℝ) (strip : ℕ → ℚ → ℚ → ℝ)
    (hp : ∀ g, 0 < g → 0 < factor g)
    (cheap : ∀ n x hi, x < hi → ∀ ε, 0 < ε →
      ∃ y, x < y ∧ y < hi ∧ strip n x y ≤ ε) :
    ∃ s : Scan m, s.Within factor strip := by
  have prev (n) (x : Slot n) :
      ∃ y : Slot n, x.off < y.off ∧
        factor (y.off-x.off) * y.err + strip n x.off y.off ≤ x.err := by
    obtain ⟨b,g,h,l⟩ := cheap n x.off _ x.upper _ (half_pos x.pos)
    have p := hp _ (sub_pos.mpr g)
    refine ⟨⟨b, x.lower.trans g.le, h, _,
      div_pos (half_pos x.pos) p⟩, g, ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ p.ne']
    linarith
  choose back up cost using prev
  let slots (n : ℕ) : ℕ → Slot n := Nat.rec (tail n) (fun _ => back n)
  let deg (n k : ℕ) := m + 1 - (n : ℤ) + k
  choose last e using reaches
  let plan : Scan m :=
    { block := fun s => (route s).1
      degree := fun s => deg (route s).1 (route s).2
      offset := fun s => (slots (route s).1 (route s).2).off
      err := fun s => (slots (route s).1 (route s).2).err
      last := last
      mono := by
        refine monotone_nat_of_le_succ fun s => ?_
        change (route _).1 ≤ (route (s+1)).1
        rw [route]
        obtain ⟨n,_|k⟩ := route s
        · exact Nat.le_succ n
        · exact le_rfl
      max s := by have := route_le s; dsimp [deg]; omega
      start := by simp [route, deg]
      step := by
        intro s
        rw [route]
        obtain ⟨n,_|k⟩ := route s <;> simp [deg]
        omega
      pos s := lt_of_lt_of_le (by unfold floorB; positivity) (Slot.lower _)
      bound s := (Slot.upper _).trans_le
        ((floor_dec.antitone (Nat.zero_le _)).trans (by simp [floorB]))
      dec := by
        refine strictAnti_nat_of_succ_lt fun s => ?_
        rw [route]
        obtain ⟨n,_|k⟩ := route s
        · exact (slots (n+1) (n+1)).upper.trans_le (slots n 0).lower
        · exact up n (slots n k)
      err_pos _ := Slot.pos _
      block_last n := by rw [e]
      degree_last n := by simp [e,deg]
      offset_last n := by
        rw [e]
        change floorB (n+1) = _
        unfold floorB
        push_cast
        rw [add_assoc, one_add_one_eq_two]
      err_last n := by rw [e]; rfl }
  refine ⟨plan, ?_⟩
  intro s
  dsimp only [plan]
  rw [route]
  obtain ⟨n,_|k⟩ := route s
  · simp [deg]
  · exact fun _ => cost n (slots n k)

end Scan
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
