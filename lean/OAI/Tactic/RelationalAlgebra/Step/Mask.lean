module
public import OAI.Tactic.RelationalAlgebra.Step.Inverse

/-! A sparse expansion step for bit-masks. Check an expansion's coverage with cost
scaling with input and output sizes, not input times ambient bit-choice count.
The witness is a running prefix mask per output row and a lookup per input row. -/

@[expose] public section
namespace OAI.Tactic.RelationalAlgebra.Step
open SIMD Op

local notation "bit(" x "," i ")" => extract _ 0 1 (lshr _ _ x i)
local notation "yes" => lit 1 1

theorem readBit (w b) (x : BitVec w) (i : BitVec b) :
    bit(x,i) = BitVec.ofBool (x.getLsbD i.toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : j = 0 := by omega
  simp [this, extract, lshr]

theorem maskAnd (w b) (x y : BitVec w) (i : BitVec b) :
    bit(Op.and _ x y,i) = Op.and 1 bit(x,i) bit(y,i) := by
  simp only [Op.and, readBit, BitVec.getLsbD_and]
  cases x.getLsbD i.toNat <;> cases y.getLsbD i.toNat <;> rfl

theorem maskOr (w b) (x y : BitVec w) (i : BitVec b) :
    bit(Op.or _ x y,i) = Op.or 1 bit(x,i) bit(y,i) := by
  simp only [Op.or, readBit, BitVec.getLsbD_or]
  cases x.getLsbD i.toNat <;> cases y.getLsbD i.toNat <;> rfl

theorem maskXor (w b) (x y : BitVec w) (i : BitVec b) :
    bit(Op.xor _ x y,i) = Op.xor 1 bit(x,i) bit(y,i) := by
  simp only [Op.xor, readBit, BitVec.getLsbD_xor]
  cases x.getLsbD i.toNat <;> cases y.getLsbD i.toNat <;> rfl

theorem maskNot (w b) (x : BitVec w) (i : BitVec b) (size : decide (2^b ≤ w) = true) :
    bit(Op.not _ x,i) = Op.not 1 bit(x,i) := by
  have h := Nat.lt_of_lt_of_le i.isLt (of_decide_eq_true size)
  simp [readBit, Op.not, h]

theorem maskZero (w b) (i : BitVec b) :
    bit(lit w 0,i) = lit 1 0 := by
  simp [readBit, lit]

private theorem onehot (w b) (i j : BitVec b)
    (h : bit(shl w b (lit w 1) j,i) = yes) : j = i := by
  rw [readBit, ofBool] at h
  simp [shl,lit] at h
  exact BitVec.eq_of_toNat_eq (by omega)

private theorem dichot : ∀ x, x = lit 1 0 ∨ x = yes := by decide
private theorem noBit {w b} (i : BitVec b) : ¬ bit(lit w 0,i) = yes := by
  rw [maskZero]
  decide

variable (n k w a b : Nat) (tags : Col (a+b)) (masks : Col w)
local notation "prev(" j ")" => sub k j (lit k (min 1 n))
local notation "ok(" j ")" => ult k j (lit k n)
local notation "mask(" j ")" => row w k n masks j
local notation "tag(" j ")" => row (a+b) k n tags j
local notation "hi(" j ")" => extract (a+b) b a (tag(j))
local notation "lo(" j ")" => extract (a+b) 0 b (tag(j))
local notation "seek(" x ")" => rank (a+b) k n tags x

-- Gate reuse by prev < j instead of j≠0 for simpler induction.
local notation "reuse(" j ")" => Op.and 1 (ult k (prev(j)) j)
    (Op.eq a (hi(prev(j))) (hi(j)))

/--
`e` points to the end of x's portion of the output.
-/
theorem maskExpand (m : BitVec w) (x : BitVec a) (i : BitVec b) (e : BitVec k)
    (small : decide (n < 2^k) = true)
    (rise : ∀ j : BitVec k, ok(j) = yes →
      Op.or 1 (Op.eq k j (lit k 0)) (ult (a+b) (tag(prev(j))) (tag(j))) = yes)
    (step : ∀ j : BitVec k, ok(j) = yes →
      Op.eq w mask(j)
        (Op.or w (shl w b (lit w 1) lo(j)) (mux w reuse(j) mask(prev(j)) (lit w 0))) = yes)
    (last : Op.or 1 (Op.eq w m (lit w 0))
      (Op.and 1 ok(e) (Op.and 1 (Op.eq a hi(e) x) (Op.eq w mask(e) m))) = yes)
    (set : bit(m,i) = yes) :
    Op.and 1 ok(seek(app a b x i)) (Op.eq (a+b) (tag(seek(app a b x i))) (app a b x i)) = yes := by
  simp only [orIff,andIff,eq_iff] at last
  rcases last with hempty|⟨he,hx,hm⟩
  · rw [hempty] at set
    exact False.elim (noBit i set)
  have findTag (d) (j : BitVec k) (dj : j.toNat < d)
      (hj : ok(j) = yes) (owner : hi(j) = x) (found : bit(mask(j),i) = yes) :
      ∃ z, ok(z) = yes ∧ tag(z) = app a b x i := by
    induction d generalizing j with
    | zero => omega
    | succ d ih =>
      rw [(eq_iff ..).mp (step j hj), maskOr, orIff] at found
      rcases found with h|h
      · refine ⟨j,hj,?_⟩
        rw [← owner, ← onehot _ _ _ _ h]
        exact split ..
      rcases dichot (reuse(j)) with stop|go
      · rw [mux0 _ _ _ _ stop] at h
        exact False.elim (noBit i h)
      rw [mux1 _ _ _ _ go] at h
      rw [andIff,ult_iff,eq_iff] at go
      rw [ult_iff] at hj
      exact ih (prev(j)) (by omega) ((ult_iff ..).mpr (Nat.lt_trans go.1 hj)) (go.2.trans owner) h
  rw [← hm] at set
  obtain ⟨z,hz,h⟩ := findTag (2^k) _ e.isLt he hx set
  rw [← h, rankInverse _ _ _ _ _ small rise hz, andIff, eq_iff]
  exact ⟨hz,rfl⟩

end OAI.Tactic.RelationalAlgebra.Step
