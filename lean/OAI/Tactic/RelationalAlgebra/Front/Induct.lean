module

public import OAI.Tactic.RelationalAlgebra.Step

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Lemmas for induction validating a log of forward inferences
-/

@[expose] section

namespace Derive

local notation "tt₁" => Op.lit 1 1

/-- Cover one block by local indices, using modular shift. -/
private theorem cover (w off v n : Nat)
    (ok : decide (n < 2^v) = true) (j : BitVec w)
    (lo : off ≤ j.toNat) (hi : j.toNat < off + n) :
    ∃ i : BitVec v, Op.ult v i (Op.lit v n) = tt₁ ∧
      j = Op.add w (Op.extract v 0 w i) (Op.lit w off) := by
  have h := of_decide_eq_true ok
  let i := Op.lit v (j.toNat - off)
  have hi' : j.toNat - off < n := by omega
  have hi'' : i.toNat = j.toNat - off := by
    simp [i, Op.lit, Nat.mod_eq_of_lt (Nat.lt_trans hi' h)]
  refine ⟨i, (Step.ult_iff ..).mpr ?_, BitVec.eq_of_toNat_eq ?_⟩
  · simpa [hi'', Op.lit, Nat.mod_eq_of_lt h]
  · simp [Op.add, Op.extract, Op.lit, hi'', Nat.sub_add_cancel lo]

def Earlier (r : Nat) (x : BitVec r) (k : Nat) : Prop := x.toNat < k

variable (r w d : Nat) (P : BitVec d → Prop)
    (key : BitVec w → BitVec d) (rank : BitVec w → BitVec r)

/-- All the facts in an interval hold if their proof rank is below a bound. -/
def Part (k lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i.toNat → i.toNat < hi → (rank i).toNat < k → P (key i)

local notation "H" => Part r w d P key rank

theorem base (n) : H Nat.zero (nat_lit 0) n := by
  intro i _ _ h
  contradiction

theorem union (k lo mid hi) (x : H k lo mid) (y : H k mid hi) : H k lo hi := by
  intro i a b
  by_cases h : i.toNat < mid
  · exact x i a h
  · exact y i (Nat.le_of_not_gt h) b

/-- Reduce a block to justifying each rank-bounded fact at the local index.
The syntax of our global index matches the scalar syntax exactly (including
the zero literal). -/
theorem block (k off v n) (ok : decide (n < 2^v) = true)
    (step : ∀ i, Op.ult v i (Op.lit v n) = tt₁ →
      Earlier r
        (rank (Op.add w (Op.extract v (nat_lit 0) w i) (Op.lit w off))) k →
      P (key (Op.add w (Op.extract v (nat_lit 0) w i) (Op.lit w off)))) :
    H k off (off+n) := by
  intro j lo hi
  obtain ⟨i,b,rfl⟩ := cover w off v n ok j lo hi
  exact step i b

theorem cite (k n) (prior : H k (nat_lit 0) n) (i y x)
    (b : Op.ult w i (Op.lit w n) = tt₁)
    (e : Op.eq d (key i) y = tt₁)
    (lt : Op.ult r (rank i) x = tt₁) (top : Earlier r x k.succ) :
    P y := by
  rw [← Step.eqElim _ _ _ e]
  apply prior i (Nat.zero_le _)
  · apply Nat.lt_of_lt_of_le ((Step.ult_iff _ _).mp b)
    simp [Op.lit, Nat.mod_le]
  · exact Nat.lt_of_lt_of_le ((Step.ult_iff _ _).mp lt) (Nat.le_of_lt_succ top)

theorem record (x y) (e : Op.eq d x y = tt₁) (proved : P y) : P x :=
  (Step.eqElim _ _ _ e).symm ▸ proved

theorem done (P : BitVec 0 → Prop)
    (key : BitVec 1 → BitVec 0) (rank : BitVec 1 → BitVec r)
    (h : ∀ k, Part r 1 0 P key rank k 0 1) :
    P (Op.lit 0 0) := by
  have hx := h _ 0 (by decide) (by decide) (Nat.lt_succ_self _)
  rwa [Step.widthZero (key 0)] at hx

theorem induction (A : Nat → Prop)
    (zero : A Nat.zero) (succ : ∀ k, A k → A k.succ) :
    ∀ k, A k :=
  Nat.rec zero succ
