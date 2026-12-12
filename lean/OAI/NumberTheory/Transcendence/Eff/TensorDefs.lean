module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Eff.Data

/-!
# Codes for tensor expressions

We directly number all tensor expressions. For the expression's index type,
we use a representation by recursion, compatible with the representations for
sum and product types.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.TensorExpr

/-- Bijection to ℕ, using 0, 1 for leaves and arithmetic progressions starting
at 2, 3 and 4 with step 3 for internal nodes. -/
def code : TensorExpr → ℕ
  | x => 0
  | one => 1
  | plus e f => 3 * Nat.pair e.code f.code + 2
  | tens e f => 3 * Nat.pair e.code f.code + 3
  | dual e => 3 * e.code + 4

theorem code_injective : Function.Injective code := by
  intro e
  induction e <;> intro f <;> cases f <;> simp only [code] <;> try omega
  all_goals simp
  case plus.plus e f he hf _ _ => exact fun h k => ⟨he h, hf k⟩
  case tens.tens e f he hf _ _ => exact fun h k => ⟨he h, hf k⟩
  case dual.dual e he _ => exact fun h => he h

theorem code_surjective : Function.Surjective code := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨x, rfl⟩
    | 1 => exact ⟨one, rfl⟩
    | n+2 =>
      have h : n / 3 < n + 2 := by omega
      obtain ⟨e, he⟩ := ih _ (lt_of_le_of_lt (Nat.unpair_left_le _) h)
      obtain ⟨f, hf⟩ := ih _ (lt_of_le_of_lt (Nat.unpair_right_le _) h)
      obtain ⟨g, hg⟩ := ih _ h
      rcases show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega with h0 | h1 | h2
      · exact ⟨e.plus f, by rw [code, he, hf, Nat.pair_unpair]; omega⟩
      · exact ⟨e.tens f, by rw [code, he, hf, Nat.pair_unpair]; omega⟩
      · exact ⟨g.dual, by rw [code, hg]; omega⟩

theorem code_bijective : Function.Bijective code := ⟨code_injective, code_surjective⟩

end OAI.NumberTheory.Transcendence.Groups.TensorExpr

namespace OAI.NumberTheory.Transcendence.Effective

open Groups

instance repTensorExpr : ERep TensorExpr := .via TensorExpr.code

instance repTensorExprIdxFI (e : TensorExpr) (n : FI) [ERep n] : ERep (e.idxFI n) :=
  TensorExpr.rec (motive := fun e => ERep (e.idxFI n)) ‹ERep n› repPUnit
    (fun _ _ a b => @repSum _ _ a b) (fun _ _ a b => @repProd _ _ a b)
    (fun _ a => a) e

variable (e : TensorExpr) (n : Type) [DecidableEq n] [Fintype n] [ERep n]

example : ERep (e.idx n) := inferInstance

end OAI.NumberTheory.Transcendence.Effective
