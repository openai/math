module

public import OAI.Tactic.SIMD.Vertical.Benes
public import OAI.Tactic.SIMD.Vertical.Compact

/-!
# Elementary routes

Shifts, sparse selection/expansion and permutation.
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical.Route

def clean (n : Nat) : Route n n :=
  ⟨fun w x => cut (w.mul n) x,
   fun i hi => .inr ⟨i, hi, fun _ _ => lane_cut hi⟩⟩

def perm (n : Nat) (ctrl : List Nat) : Route n n :=
  (benes n ctrl).route

def restrict (n s : Nat) : Route n n where
  run w x := Nat.land (splat n w s) x
  spec i hi := by
    simp only [lane_and hi, lane_splat hi]
    cases s.testBit i
    · left; intro w x; simp
    · exact .inr ⟨i, hi, fun w x => by simp⟩

theorem exists_lane_fill {n t : Nat} (ht : t.testBit 0) (i) (hi : i < n) :
    ∃ j, j < n ∧ t.testBit j ∧ ∀ w x, lane n w (fill n w t x) i = lane n w x j := by
  induction i with
  | zero => exact ⟨0, hi, ht, fun _ _ => lane_fill hi ht⟩
  | succ i ih =>
    cases h : t.testBit (i+1)
    · obtain ⟨j, hj, hs, e⟩ := ih (by omega)
      exact ⟨j, hj, hs, fun w x => (lane_fill_next hi h).trans (e w x)⟩
    · exact ⟨_, hi, h, fun _ _ => lane_fill hi h⟩

/-- Repeat at every non-start lane. -/
def runs (n starts : Nat) : Route n n :=
  let t := Nat.lor starts 1
  { run := fun w x => cut (w.mul n) (fill n w t x)
    spec := by
      intro i hi
      have ht : t.testBit 0 = true := by
        change (starts ||| 1).testBit _ = _
        rw [Nat.testBit_or]
        simp
      obtain ⟨j,hj,_,h⟩ := exists_lane_fill ht i hi
      exact .inr ⟨j,hj,fun w x => (lane_cut hi).trans (h w x)⟩ }

theorem lane_mux_bit {n w c x y i : Nat} (hi : i < n) :
    lane n w (mux n w c x y) i = cond (c.testBit i) (lane n w x i) (lane n w y i) := by
  rw [lane_mux hi, ← BitVec.getLsbD_eq_getElem, lane_getLsbD (show 0 < 1 by decide),
    Nat.zero_mul, Nat.zero_add]

/-- lane i gets lane i+d if that
lane exists and ctrl has bit i+d. -/
def low (n d ctrl : Nat) : Route n n where
  run w x := mux n w ((cut n ctrl).shiftRight d) (x.shiftRight d) x
  spec i hi := by
    simp only [lane_mux_bit hi]
    rw [show (cut n ctrl).shiftRight d = _ >>> d from rfl, Nat.testBit_shiftRight, testBit_cut]
    by_cases t : ctrl.testBit (d+i) && decide (d+i<n)
    · rw [t]
      refine .inr ⟨d+i, by grind, fun w x => ?_⟩
      change lane n w (x >>> d) i = _
      refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
      rw [lane_getLsbD hk, lane_getLsbD hk, Nat.testBit_shiftRight, Nat.add_left_comm]
    · rw [Bool.not_eq_true] at t
      rw [t]
      exact .inr ⟨i, hi, fun _ _ => rfl⟩

def high (n d ctrl : Nat) : Route n n where
  run w x := mux n w ((ctrl.shiftRight d).shiftLeft d) (x.shiftLeft d) x
  spec i hi := by
    let s := (ctrl >>> d) <<< d
    simp only [lane_mux_bit hi]
    cases h : s.testBit i
    · exact .inr ⟨i, hi, fun _ _ => rfl⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      refine .inr ⟨i-d, by omega, fun w x => ?_⟩
      change lane n w (x <<< d) i = _
      refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
      rw [lane_getLsbD hk, lane_getLsbD hk, Nat.testBit_shiftLeft,
        decide_eq_true (by omega), show k*n+i-d = k*n+(i-d) by omega, Bool.true_and]

/-- No constraint on out-of-range rows. -/
def down (n d : Nat) := low n d (mask n)
def up (n d : Nat) := high n d (mask n)

/-- Compaction stages (as in `Compact`, controls from prefix hole counts),
towards low or high positions. No need to count: weak routing semantics. -/
def stages (extract : Bool) (n s d : Nat) : Route n n :=
  d.rec (.id n) fun k ih =>
    let ctrl := Compact.holePlane n s k
    if extract then ih.trans (low n (one k) ctrl)
    else (high n (one k) ctrl).trans ih

def compact (n d s : Nat) := stages true n s d

def expand (n d s : Nat) : Route n n :=
  (stages false n s d).trans (runs n s)

end OAI.Tactic.SIMD.Vertical.Route
