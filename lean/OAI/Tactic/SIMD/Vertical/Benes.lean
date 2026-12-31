module

public import OAI.Tactic.SIMD.Vertical.Route

/-!
# Beneš-style permutation network

Distance-`d` swaps in parallel by a masked XOR "delta swap". Each stage is
a permutation independently of its control bits; we use a Beneš-style
network for expressivity, without needing a theorem on its completeness.
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

namespace Benes

/-- Disjoint, in-range pairs (i, i+d) selected by bits of m. -/
def Good (n d m : Nat) : Prop :=
  ∀ i, m.testBit i = true → i+d < n ∧ m.testBit (i+d) = false

/-- Force a raw pair mask to be good by excluding upper endpoints. -/
def safe (n d raw : Nat) : Nat :=
  let lo := cut (n.sub d) raw
  Nat.xor lo (Nat.land lo (lo.shiftLeft d))

theorem safe_good {n d raw : Nat} : Good n d (safe n d raw) := by
  let l := cut (n-d) raw
  have key (i : Nat) (h : (safe n d raw).testBit i = true) :
      l.testBit i = true ∧ (l <<< d).testBit i = false := by
    change (l ^^^ (l &&& (l <<< d))).testBit i = true at h
    rw [Nat.testBit_xor, Nat.testBit_and] at h
    grind
  intro i hi
  obtain ⟨h, _⟩ := key i hi
  constructor
  · rw [testBit_cut, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · rw [← Bool.not_eq_true]
    intro hs
    have := (key (i+d) hs).2
    simp [Nat.testBit_shiftLeft, h] at this

theorem and_good {n d m c : Nat} (h : Good n d m) : Good n d (m &&& c) := by
  intro i hi
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  obtain ⟨h₁, h₂⟩ := h i hi.1
  exact ⟨h₁, by rw [Nat.testBit_and, h₂, Bool.false_and]⟩

def idx (d m i : Nat) :=
  if m.testBit i then i+d
  else if d ≤ i ∧ m.testBit (i-d) then i-d
  else i

theorem idx_lt {n d m i : Nat} (h : Good n d m) (hi : i < n) : idx d m i < n := by
  unfold idx
  split
  next t => exact (h i t).1
  next => split <;> omega

theorem idx_twice {n d m i : Nat} (h : Good n d m) : idx d m (idx d m i) = i := by
  conv => lhs; arg 3; unfold idx
  split
  next t => simp [idx, (h i t).2, t]
  next t =>
    split
    next u => simp [idx, u.2, Nat.sub_add_cancel u.1]
    next u => rw [idx, ite_eq_right t, ite_eq_right u]

def delta (n d m w x : Nat) : Nat :=
  let z := Nat.land (splat n w m) (Nat.xor x (x.shiftRight d))
  Nat.xor (Nat.xor x z) (z.shiftLeft d)

/-- Left shift with masked source doesn't leak between planes. -/
theorem shift_test {n d w m i k x : Nat} (h : Good n d m) (hi : i < n) :
    let z := splat n w m &&& x
    (z <<< d).testBit (k*n+i) =
      (decide (d ≤ i) && z.testBit (k*n+(i-d))) := by
  simp only [Nat.testBit_shiftLeft]
  by_cases hd : d ≤ i
  · rw [decide_eq_true hd, decide_eq_true (by omega), show k*n+i-d = k*n+(i-d) by omega]
  rw [decide_eq_false hd, Bool.false_and, ← Bool.not_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨hle, ht⟩
  let q := (k*n+i-d)/n
  let r := (k*n+i-d)%n
  have hr : r < n := Nat.mod_lt _ (by omega)
  have he : q*n+r = k*n+i-d := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
  rw [← he, Nat.testBit_and, testBit_splat hr, Bool.and_eq_true, Bool.and_eq_true] at ht
  have hs := (h r ht.1.1).1
  have hh : r+d = i := calc
    _ = (q*n+(r+d))%n := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    _ = (k*n+i)%n := by rw [← Nat.add_assoc, he, Nat.sub_add_cancel hle]
    _ = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  omega

theorem lane_delta {n d m w x i : Nat} (h : Good n d m) (hi : i < n) :
    lane n w (delta n d m w x) i = lane n w x (idx d m i) := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  let z := splat n w m &&& (x ^^^ (x >>> d))
  rw [lane_getLsbD hk, lane_getLsbD hk]
  change (x ^^^ z ^^^ (z <<< d)).testBit _ = _
  rw [Nat.testBit_xor, Nat.testBit_xor, shift_test h hi]
  simp only [z, Nat.testBit_and, testBit_splat hi,
    testBit_splat (show i-d < n by omega), decide_eq_true hk,
    Bool.and_true, Nat.testBit_xor, Nat.testBit_shiftRight]
  unfold idx
  have hup (hd : d ≤ i) (ht : m.testBit (i-d) = true) : m.testBit i = false := by
    simpa only [Nat.sub_add_cancel hd] using (h (i-d) ht).2
  rw [show d + (k*n+i) = k*n+(i+d) by omega]
  by_cases hd : d ≤ i
  · rw [show d + (k*n+(i-d)) = k*n+i by omega]
    have := hup hd
    grind
  · grind

def swap (n d m : Nat) (h : Good n d m) : Permutation n :=
  cond (m.beq 0) (.id n) {
    fwd := delta n d m
    rev := delta n d m
    src := idx d m
    dst := idx d m
    src_lt := idx_lt h
    dst_lt := idx_lt h
    dst_src _ := idx_twice h
    src_dst _ := idx_twice h
    lane_fwd := lane_delta h
    lane_rev := lane_delta h
  }

/-- Process control planes from outer (small distances) to inner (large).
For intended depths the extra return value generates square-wave masks:
runs of d ones then d zeros, from double-period wave xor its shift by d.
We do not rely on this in proofs (masks sanitized anyway). -/
def build (n : Nat) : List Nat → Nat → Nat × Permutation n
    | [] => fun _ => (mask n, .id n)
    | c::cs => fun d =>
      let inner := build n cs (Nat.shiftLeft d 1)
      let a := inner.1
      let raw := Nat.xor a (Nat.shiftLeft a d)
      let base := safe n d raw
      let stage := fun f => swap n d (Nat.land base f) (and_good safe_good)
      (raw, ((stage c).trans inner.2).trans (stage (c.shiftRight d)))

end Benes

/-- Beneš-style network. Intended controls:

* `depth n` planes, low dimension first. Plane k controls swap stages
  with distance d = 2^k; indices i and i+d (when bit k of i is zero and
  i+d<n) are swapped iff control bit set.
* Forward order: front stage of each plane (k increasing), then rear
  stages (k decreasing). Front control bit at i; rear at i+d.
  Thus last plane only needs front controls.

For any controls we get some permutation. Keep number of planes modest
(distances double with each plane; see `SIMD.Backend` for size limits).
-/
def benes (n : Nat) (ctrl : List Nat) := (Benes.build n ctrl 1).2

end OAI.Tactic.SIMD.Vertical
