module

public import OAI.Tactic.SIMD.Vertical.Route

/-!
# Striped routes

Instead of a single run on a wide payload, run on parallel stripes of
planes, skipping empty ones. In particular they share mask computations.
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical.Route

namespace Stripe

def go (m n b : Nat) (f : Nat → Nat) (d : Nat) : Nat → Nat :=
  d.rec (fun x => cond (x.beq 0) 0 (cut (b.mul n) (f x))) fun k ih x =>
    let low := b.shiftLeft k
    let s := low.mul m
    Nat.lor (ih (cut s x)) ((ih (x.shiftRight s)).shiftLeft (low.mul n))

/-- Output row i from row j (m for null). -/
def Source {m n : Nat} (r : Route m n) (i j : Nat) : Prop :=
  ∀ w x, lane n w (r.run w x) i = if j < m then lane m w x j else 0

theorem of_source {m n b : Nat} {f : Nat → Nat} {i j : Nat} (hi : i < n)
    (h : ∀ x, lane n b (f x) i = if j < m then lane m b x j else 0) (d x k : Nat) :
    (go m n b f d x).testBit (k*n+i) =
      (decide (k < b*2^d ∧ j < m) && x.testBit (k*m+j)) := by
  induction d generalizing x k with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one]
    change (cond (x.beq 0) 0 (cut (b*n) (f x))).testBit _ = _
    by_cases hx : x = 0
    · subst x; simp
    rw [show (x.beq 0) = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hx, Bool.cond_false, testBit_cut_v hi]
    by_cases hk : k < b
    · rw [← lane_getLsbD hk, h]
      split
      next hj => rw [lane_getLsbD hk]; simp [hk, hj]
      next hj => simp [hj]
    · simp [hk]
  | succ d ih =>
    change ((go m n b f d (cut ((b <<< d)*m) x)) |||
        (go m n b f d (x >>> ((b <<< d)*m)) <<< ((b <<< d)*n))).testBit _ = _
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.shiftLeft_eq, Nat.testBit_or,
        testBit_shl_v hi, ih, ih, testBit_shr_v]
    by_cases hj : j < m
    · rw [testBit_cut_v hj]
      by_cases hk : b*2^d ≤ k
      · rw [Nat.add_sub_of_le hk]
        grind
      · grind
    · simp [hj]

theorem lane_go {m n w b d : Nat} {f : Nat → Nat} {i j : Nat} (hi : i < n)
    (h : ∀ x, lane n b (f x) i = if j < m then lane m b x j else 0)
    (hw : w ≤ b*2^d) (x : Nat) :
    lane n w (cut (w*n) (go m n b f d x)) i =
      if j < m then lane m w x j else 0 := by
  rw [lane_cut hi]
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  have hk' := Nat.lt_of_lt_of_le hk hw
  rw [lane_getLsbD hk, of_source hi h]
  split
  next hj => simp [hj, hk', lane_getLsbD hk]
  next hj => simp [hj]

def run {m n : Nat} (r : Route m n) (parts w x : Nat) :=
  let b := (w.add (parts.sub 1)).div parts
  cut (w.mul n) (go m n b (r.run b) (depth parts) x)

theorem test_run {m n : Nat} {r : Route m n} {parts : Nat} (hp : 0 < parts)
    {i j : Nat} (hi : i < n) (h : Source r i j) (w x : Nat) :
    lane n w (run r parts w x) i = if j < m then lane m w x j else 0 := by
  let b := (w + (parts - 1)) / parts
  have hw : w ≤ b*2^(depth parts) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left b (le_pow_depth parts))
    have := (Nat.div_le_iff_le_mul_add_pred hp).mp (show (w + (parts - 1)) / parts ≤ b from Nat.le_refl _)
    rw [Nat.mul_comm]; omega
  exact lane_go hi (h b) hw x

end Stripe

/-- Run in stripes across payload, aiming for `extra+1` nonempty stripes. -/
def stripe {m n : Nat} (extra : Nat) (r : Route m n) : Route m n where
  run := Stripe.run r (extra+1)
  spec i hi := by
    rcases r.spec i hi with h|⟨j,hj,h⟩
    · have s : Stripe.Source r i m := fun w x => by simp [h]
      left
      intro w x
      simpa using Stripe.test_run (Nat.succ_pos extra) hi s w x
    · have s : Stripe.Source r i j := fun w x => by simp [h,hj]
      right
      refine ⟨j,hj,fun w x => ?_⟩
      simpa [hj] using Stripe.test_run (Nat.succ_pos extra) hi s w x

end OAI.Tactic.SIMD.Vertical.Route
