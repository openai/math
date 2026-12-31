module

public import OAI.Tactic.SAT.Tables
public import OAI.Tactic.SIMD.Vertical.Basic
public import OAI.Tactic.SIMD.Vertical.Compact
public import OAI.Tactic.SIMD.Vertical.Benes

/-! # Typed packed vectors -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

/-- A vector of `n` values of type `α` per its codec.
In vertical layout like `SIMD.lane`; high bits don't matter. -/
structure Vec (n : Nat) (α : Type) where
  raw : Nat

abbrev Mask (n : Nat) := Vec n Bool

namespace Vec

variable {n m w : Nat} {α β : Type} [Codec α] [Codec β]

def read (v : Vec n α) (i : Nat) : α :=
  Codec.decode (lane n _ v.raw i)

def pair (x : Vec n α) (y : Vec n β) : Vec n (α × β) :=
  ⟨Vertical.append n (Codec.width β) (Codec.width α) y.raw x.raw⟩

def fst (p : Vec n (α × β)) : Vec n α :=
  ⟨Vertical.extract n (Codec.width (α × β)) 0 (Codec.width α) p.raw⟩

def snd (p : Vec n (α × β)) : Vec n β :=
  ⟨Vertical.extract n (Codec.width (α × β)) (Codec.width α) (Codec.width β) p.raw⟩

def prev (x : Vec n α) : Vec n α := ⟨Nat.shiftLeft x.raw 1⟩

def next (x : Vec n α) : Vec n α := ⟨Nat.shiftRight x.raw 1⟩

def resize (x : Vec n α) (m : Nat) : Vec m α :=
  ⟨Vertical.resize n m (Codec.width α) x.raw⟩

def cat (x : Vec n α) (y : Vec m α) : Vec (n+m) α :=
  ⟨Nat.lor (x.resize (n+m)).raw (Nat.shiftLeft (y.resize (n+m)).raw n)⟩

/-- Select rows by mask (one bits kept), set output length `m`. -/
def keep (x : Vec n α) (s : Mask n) (m : Nat) : Vec m α :=
  ⟨Vertical.pext n m (Codec.width α) s.raw x.raw⟩

/-- Expand to be constant along segments with starts mask `s`. -/
def expand (x : Vec m α) (s : Mask n) : Vec n α :=
  ⟨Vertical.fill n (Codec.width α) s.raw (Vertical.pdep n m (Codec.width α) s.raw x.raw)⟩

def fwd (x : Vec n α) (p : Vertical.Permutation n) : Vec n α :=
  ⟨p.fwd (Codec.width α) x.raw⟩

def rev (x : Vec n α) (p : Vertical.Permutation n) : Vec n α :=
  ⟨p.rev (Codec.width α) x.raw⟩

def eq (x y : Vec n α) : Mask n :=
  ⟨Vertical.eq n (Codec.width α) x.raw y.raw⟩

/-- Comparison of two vectors, assuming `n = m`. -/
def matchesVec (x : Vec n α) (y : Vec m α) : Bool :=
  let b := Nat.mul (Codec.width α) n
  Nat.beq (Vertical.cut b x.raw) (Vertical.cut b y.raw)

def mux (p : Mask n) (x y : Vec n α) : Vec n α :=
  ⟨Vertical.mux n (Codec.width α) p.raw x.raw y.raw⟩

def initial (n k : Nat) : Mask n := ⟨Vertical.mask k⟩

def and (x y : Mask n) : Mask n := ⟨Nat.land x.raw y.raw⟩

def or (x y : Mask n) : Mask n := ⟨Nat.lor x.raw y.raw⟩

def not (x : Mask n) : Mask n := ⟨Nat.xor x.raw (Vertical.mask n)⟩

def imp (x y : Mask n) : Mask n := or x.not y

def count (x : Mask n) := Vertical.count n x.raw

def all (x : Mask n) := x.matchesVec (initial n n)

def iota (n w : Nat) : Vec n (BitVec w) := ⟨Vertical.iota n w⟩

def lit (n w x : Nat) : Vec n (BitVec w) := ⟨Vertical.broadcast n w x⟩

def setWidth (x : Vec n (BitVec w)) (w' : Nat) : Vec n (BitVec w') :=
  ⟨Vertical.extract n w 0 w' x.raw⟩

def bit (x : Vec n (BitVec w)) (k : Nat) : Mask n :=
  ⟨Vertical.extract n w k 1 x.raw⟩

/-- Toggle low bit if `p`. -/
def toggle (x : Vec n (BitVec w)) (p : Mask n) : Vec n (BitVec w) :=
  ⟨Nat.xor x.raw (Vertical.cut n p.raw)⟩

def add (x y : Vec n (BitVec w)) : Vec n (BitVec w) := ⟨Vertical.add n w x.raw y.raw⟩

def sub (x y : Vec n (BitVec w)) : Vec n (BitVec w) := ⟨Vertical.sub n w x.raw y.raw⟩

def ult (x y : Vec n (BitVec w)) : Mask n := ⟨Vertical.ult n w x.raw y.raw⟩

def ule (x y : Vec n (BitVec w)) : Mask n := (y.ult x).not

/-! ## Lane specifications -/

variable {i : Nat}

theorem read_mask {v : Mask n} :
    v.read i = v.raw.testBit i := by
  change Codec.decode (α := Bool) (lane n 1 v.raw i) = _
  rw [Vertical.lane_one_bit]
  exact Codec.decode_encode _

theorem read_pair {x : Vec n α} {y : Vec n β} (hi : i < n) :
    (x.pair y).read i = (x.read i, y.read i) := by
  apply Codec.encode_injective
  simp only [read, pair, Codec.encode_decode]
  change lane n (Codec.width β + Codec.width α) _ i =
    Codec.encode (α := β) (Codec.decode _) ++ Codec.encode (α := α) (Codec.decode _)
  rw [Vertical.lane_append hi, Codec.encode_decode, Codec.encode_decode]

theorem read_fst {x : Vec n (α × β)} (hi : i < n) :
    x.fst.read i = (x.read i).1 :=
  congrArg Codec.decode (Vertical.lane_extract hi)

theorem read_snd {x : Vec n (α × β)} (hi : i < n) :
    x.snd.read i = (x.read i).2 :=
  congrArg Codec.decode (Vertical.lane_extract hi)

theorem read_resize {x : Vec n α} (hi : i < m) (hi' : i < n) :
    (x.resize m).read i = x.read i := by
  simp only [read, resize, Vertical.lane_resize hi, ite_eq_left hi']

private theorem lane_shift {x j : Nat} (h : j ≤ i) :
    lane n w (Nat.shiftLeft x j) i = lane n w x (i-j) := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, lane_getLsbD hk]
  change (x <<< j).testBit (k*n+i) = _
  rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
    Nat.add_sub_assoc h]

theorem read_prev {x : Vec n α} (hi : 0 < i) :
    x.prev.read i = x.read (i-1) :=
  congrArg Codec.decode (lane_shift hi)

theorem read_next {x : Vec n α} :
    x.next.read i = x.read (i+1) := by
  apply congrArg Codec.decode
  change lane n _ (x.raw >>> 1) i = _
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, lane_getLsbD hk, Nat.testBit_shiftRight,
    Nat.add_comm 1, Nat.add_assoc]

private theorem lane_cat_pad {y : Nat} (hi : i < n) :
    lane (n+m) w (Vertical.resize m (n+m) w y <<< n) i = 0#w := by
  have h : lane (n+m) w (Vertical.resize m (n+m) w y) (m+i) = 0#w := by
    rw [Vertical.lane_resize (by omega), ite_eq_right (by omega)]
    rfl
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [lane_getLsbD hk, Nat.testBit_shiftLeft, BitVec.getLsbD_zero]
  cases k with
  | zero => rw [Nat.zero_mul, decide_eq_false (by omega), Bool.false_and]
  | succ k =>
    rw [Nat.succ_mul, show k*(n+m)+(n+m)+i-n = k*(n+m)+(m+i) by omega,
      ← lane_getLsbD (by omega : k < w), h, BitVec.getLsbD_zero, Bool.and_false]

theorem read_cat_left {x : Vec n α} {y : Vec m α} (hi : i < n) :
    (x.cat y).read i = x.read i := by
  have h : i < n+m := by omega
  simp only [read, cat, resize, Vertical.lane_or h, Vertical.lane_resize h, ite_eq_left hi]
  erw [lane_cat_pad hi, BitVec.or_zero]

theorem read_cat_right {x : Vec n α} {y : Vec m α} (hi : i < m) :
    (x.cat y).read (n+i) = y.read i := by
  have h : n+i < n+m := by omega
  simp only [read, cat, resize, Vertical.lane_or h, Vertical.lane_resize h]
  erw [ite_eq_right (by omega), BitVec.zero_or, lane_shift (by omega), Nat.add_sub_cancel_left,
    Vertical.lane_resize (by omega), ite_eq_left hi]

theorem read_fwd {x : Vec n α} {p : Vertical.Permutation n} (hi : i < n) :
    (x.fwd p).read i = x.read (p.src i) :=
  congrArg Codec.decode (p.lane_fwd hi)

theorem read_rev {x : Vec n α} {p : Vertical.Permutation n} (hi : i < n) :
    (x.rev p).read i = x.read (p.dst i) :=
  congrArg Codec.decode (p.lane_rev hi)

theorem read_eq {x y : Vec n α} (hi : i < n) :
    (x.eq y).read i ↔ x.read i = y.read i := by
  apply Iff.trans _ Codec.decode_injective.eq_iff.symm
  change Codec.decode (α := Bool) (lane n 1 (Vertical.eq _ _ _ _) i) = true ↔ _
  rw [Vertical.lane_eq hi]
  erw [Codec.decode_encode]
  exact beq_iff_eq

theorem read_match {x y : Vec n α} (h : x.matchesVec y) (hi : i < n) :
    x.read i = y.read i := by
  have h : Vertical.cut (Codec.width α * n) x.raw = Vertical.cut (Codec.width α * n) y.raw := by
    unfold matchesVec at h
    exact Nat.eq_of_beq_eq_true h
  unfold read
  rw [← Vertical.lane_cut hi, h, Vertical.lane_cut hi]

theorem read_mux {p : Mask n} {x y : Vec n α} (hi : i < n) :
    (p.mux x y).read i = if p.read i then x.read i else y.read i := by
  simp only [read, mux, Vertical.lane_mux hi]
  change Codec.decode (cond (p.read i) _ _) = if p.read i then _ else _
  cases p.read i <;> rfl

theorem read_initial {k : Nat} :
    (initial n k).read i ↔ i < k := by
  simp only [read_mask, initial, Vertical.testBit_mask, decide_eq_true_eq]

theorem read_and {x y : Mask n} :
    (x.and y).read i ↔ x.read i ∧ y.read i := by
  simp only [read_mask, and]
  change (x.raw &&& y.raw).testBit i = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]

theorem read_or {x y : Mask n} :
    (x.or y).read i ↔ x.read i ∨ y.read i := by
  simp only [read_mask, or]
  change (x.raw ||| y.raw).testBit i = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true]

theorem read_not {x : Mask n} (hi : i < n) :
    x.not.read i ↔ ¬ x.read i := by
  simp only [read_mask, not]
  change (x.raw ^^^ Vertical.mask n).testBit i = true ↔ _
  rw [Nat.testBit_xor, Vertical.testBit_mask, decide_eq_true hi]
  simp

theorem read_imp {x y : Mask n} (hi : i < n) :
    (x.imp y).read i ↔ (x.read i → y.read i) := by
  rw [imp, read_or, read_not hi]
  cases x.read i <;> simp

theorem of_all {x : Mask n} (h : x.all) (hi : i < n) :
    x.read i := by
  unfold all at h
  rw [read_match h hi, read_initial]
  exact hi

theorem read_iota (hi : i < n) :
    (iota n w).read i = BitVec.ofNat w i :=
  Vertical.lane_iota hi

theorem read_lit {x : Nat} (hi : i < n) :
    (lit n w x).read i = BitVec.ofNat w x :=
  Vertical.lane_broadcast hi

theorem read_setWidth {x : Vec n (BitVec w)} {w' : Nat} (hi : i < n) :
    (x.setWidth w').read i = (x.read i).setWidth w' := by
  refine (Vertical.lane_extract hi).trans ?_
  change (x.read i).extractLsb' 0 w' = _
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]

theorem read_bit {x : Vec n (BitVec w)} {k : Nat} (hi : i < n) :
    (x.bit k).read i = (x.read i).getLsbD k := by
  refine (congrArg Codec.decode (Vertical.lane_extract hi)).trans ?_
  exact BitVec.getElem_extractLsb' (i := 0) (len := 1) (by decide)

theorem read_toggle {x : Vec n (BitVec w)} {p : Mask n} (hi : i < n) :
    (x.toggle p).read i = if p.read i then x.read i ^^^ 1#w else x.read i := by
  have h : lane n w (Vertical.cut n p.raw) i = if p.read i then 1#w else 0#w := by
    refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    rw [lane_getLsbD hj, Vertical.testBit_cut, read_mask]
    cases j with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, decide_eq_true hi, Bool.and_true]
      split <;> simp_all
    | succ j =>
      rw [Nat.succ_mul, decide_eq_false (by omega), Bool.and_false]
      split <;> simp
  refine (Vertical.lane_xor (w := w) hi).trans ?_
  rw [h]
  split
  · rfl
  · exact BitVec.xor_zero

theorem read_add {x y : Vec n (BitVec w)} (hi : i < n) :
    (x.add y).read i = x.read i + y.read i :=
  Vertical.lane_add hi

theorem read_sub {x y : Vec n (BitVec w)} (hi : i < n) :
    (x.sub y).read i = x.read i - y.read i :=
  Vertical.lane_sub hi

theorem read_ult {x y : Vec n (BitVec w)} (hi : i < n) :
    (x.ult y).read i ↔ x.read i < y.read i := by
  change Codec.decode (α := Bool) (lane n 1 (Vertical.ult _ _ _ _) i) = true ↔ _
  rw [Vertical.lane_ult hi]
  erw [Codec.decode_encode]
  exact BitVec.ult_iff_lt

theorem read_ule {x y : Vec n (BitVec w)} (hi : i < n) :
    (x.ule y).read i ↔ x.read i ≤ y.read i := by
  rw [ule, read_not hi, read_ult hi, BitVec.not_lt]

end Vec

end OAI.Tactic.SAT.Check
