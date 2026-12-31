module

public import OAI.Tactic.SAT.Check.Vector

/-! # Key endpoint and literal compression -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

/-- Parameters controlling literal truncation and key endpoint compression.
Each compressed endpoint bit expands into a nonempty run (`repeats`,
least significant first). -/
structure Config where
  bits : Nat
  repeats : List Nat

namespace Config

def width (c : Config) := c.repeats.length
def out : List Nat → Nat
  | [] => 0
  | r :: rs => out rs + r

def stretch : (rs : List Nat) → BitVec rs.length → BitVec (out rs)
  | [], _ => 0
  | r :: rs, x =>
    stretch rs (x.extractLsb' 1 rs.length) ++
    (if x.getLsbD 0 then BitVec.allOnes r else (0 : BitVec r))

def decode (c : Config) (x : BitVec c.width) : W :=
  (stretch c.repeats x).setWidth 32

variable {n : Nat}

def stretchVec : (rs : List Nat) → Vec n (BitVec rs.length) → Vec n (BitVec (out rs))
  | [], _ => ⟨0⟩
  | r :: rs, x =>
    let hi := stretchVec rs ⟨Vertical.extract n (rs.length + 1) 1 rs.length x.raw⟩
    let lo := Vertical.splat n r (x.bit 0).raw
    ⟨Vertical.append n (out rs) r hi.raw lo⟩

def decodeVec (c : Config) (x : Vec n (BitVec c.width)) : Vec n W :=
  (stretchVec c.repeats x).setWidth 32

def check (c : Config) : Bool :=
  Nat.ble 2 c.bits &&
  c.repeats.all (Nat.ble 1) &&
  Nat.beq (out c.repeats) 32

structure WF (c : Config) : Prop where
  bits : 2 ≤ c.bits
  pos : ∀ r ∈ c.repeats, 1 ≤ r
  sum : out c.repeats = 32

variable {c : Config}

theorem of_check (h : c.check) : c.WF := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem append_lt {w r : Nat} {x y : BitVec w} {a b : BitVec r}
    (h : x < y ∨ x = y ∧ a < b) : x ++ a < y ++ b := by
  rw [BitVec.lt_def, BitVec.toNat_append, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  rcases h with h | ⟨rfl, h⟩
  · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have := Nat.mul_le_mul_right (2^r) (BitVec.lt_def.mp h)
    rw [Nat.succ_mul] at this
    have := a.isLt
    omega
  · exact Nat.add_lt_add_left (BitVec.lt_def.mp h) _

private theorem split_lt {w : Nat} {x y : BitVec (w+1)} (h : x < y) :
    x.extractLsb' 1 w < y.extractLsb' 1 w ∨
      (x.extractLsb' 1 w = y.extractLsb' 1 w ∧ x.getLsbD 0 = false ∧ y.getLsbD 0) := by
  have step (z : BitVec (w+1)) :
      (z.extractLsb' 1 w).toNat * 2 + (z.getLsbD 0).toNat = z.toNat := by
    have hz : z.getLsbD 0 = z.getLsb 0 := by simp
    rw [hz, ← BitVec.toNat_concat, BitVec.concat_extractLsb'_getLsb]
  rw [BitVec.lt_def, ← step x, ← step y] at h
  rw [BitVec.lt_def]
  apply Or.imp_right (And.imp_left BitVec.eq_of_toNat_eq)
  suffices ∀ a b : Bool, ∀ i j : Nat, i*2 + a.toNat < j*2 + b.toNat →
      i < j ∨ i = j ∧ a = false ∧ b from this _ _ _ _ h
  intro a b i j
  cases a <;> cases b <;> simp <;> omega

private theorem stretch_lt {rs : List Nat} {x y : BitVec rs.length}
    (hp : ∀ r ∈ rs, 1 ≤ r) (h : x < y) :
    stretch rs x < stretch rs y := by
  induction rs with
  | nil =>
    rw [BitVec.lt_def] at h
    have : y.toNat < 1 := y.isLt
    omega
  | cons r rs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hp
    rw [stretch, stretch]
    apply append_lt
    rcases split_lt h with h' | ⟨he, hx, hy⟩
    · exact .inl (ih hp.2 h')
    · refine .inr ⟨congrArg _ he, ?_⟩
      rw [ite_eq_right (Bool.eq_false_iff.mp hx), ite_eq_left hy, BitVec.lt_def,
        BitVec.toNat_allOnes]
      exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))

theorem decode_mono (hc : c.WF) {x y : BitVec c.width} (h : x ≤ y) :
    c.decode x ≤ c.decode y := by
  rw [decode, decode, BitVec.le_def,
    BitVec.toNat_setWidth_of_le (Nat.le_of_eq hc.sum),
    BitVec.toNat_setWidth_of_le (Nat.le_of_eq hc.sum)]
  rcases Nat.lt_or_eq_of_le (BitVec.le_def.mp h) with hxy | hxy
  · exact Nat.le_of_lt (BitVec.lt_def.mp (stretch_lt hc.pos (BitVec.lt_def.mpr hxy)))
  · rw [BitVec.eq_of_toNat_eq hxy]; exact Nat.le_refl _

private theorem read_stretchVec {rs : List Nat} {x : Vec n (BitVec rs.length)}
    {i : Nat} (hi : i < n) :
    (stretchVec rs x).read i = stretch rs (x.read i) := by
  induction rs with
  | nil =>
    rw [stretchVec, stretch]
    exact Vertical.lane_zero
  | cons r rs ih =>
    rw [stretchVec, stretch]
    let y : Vec n (BitVec rs.length) := ⟨Vertical.extract n (rs.length + 1) 1 rs.length x.raw⟩
    have hy : y.read i = (x.read i).extractLsb' 1 rs.length := Vertical.lane_extract hi
    refine (Vertical.lane_append hi).trans ?_
    change (stretchVec rs y).read i ++ lane _ _ _ _ = _
    rw [ih, hy, Vertical.lane_splat hi, ← Vec.read_mask, Vec.read_bit hi]
    cases (x.read i).getLsbD 0 <;> rfl

theorem read_decodeVec {x : Vec n (BitVec c.width)} {i : Nat} (hi : i < n) :
    (c.decodeVec x).read i = c.decode (x.read i) := by
  rw [decodeVec, Vec.read_setWidth hi]
  exact congrArg (BitVec.setWidth 32) (read_stretchVec hi)

theorem flip_setWidth (hc : c.WF) {x : BitVec c.bits} :
    (x ^^^ 1#(c.bits)).setWidth 32 = flip (x.setWidth 32) := by
  have h : 0 < c.bits := Nat.lt_trans (by decide : 0 < 1) hc.bits
  rw [BitVec.setWidth_xor, BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt h]
  rfl

theorem local_setWidth {w : Nat} {x : BitVec w} :
    isLocal (x.setWidth 32) = x.getLsbD 1 := by
  rw [isLocal, BitVec.getLsbD_setWidth]
  rfl

end Config

end OAI.Tactic.SAT.Check
