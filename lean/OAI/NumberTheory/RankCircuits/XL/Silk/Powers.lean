module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Objects

/-!
# Silk prover: powers
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

noncomputable section
variable {F : Type*} [Field F]

abbrev s_pow (A : Span F) (n : ℕ) := A ^ n
abbrev ghost (A : Span F) (n : ℕ) := A ^ n.pred
abbrev positive (n : ℕ) := 0 < n

variable (A B : Span F) (n : ℕ)

lemma positiveLit (n : ℕ) : positive (n+1) := Nat.zero_lt_succ _

lemma powerDiag : ∀ B, M A B B → M (A^n) B B := by
  intro X h
  unfold M at *
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_right h _) ih

lemma ghostDiag : ∀ B, M A B B → M (ghost A n) B B :=
  powerDiag A n.pred

lemma powZeroBack (h : A^n ≤ 0) : A ≤ 0 :=
  le_of_eq (eq_zero_of_pow_eq_zero (le_antisymm h bot_le))

lemma powOne (h : 1 ≤ A) : 1 ≤ A ^ n := one_le_pow₀ h

lemma powMono (h : A ≤ B) : A^n ≤ B^n := pow_le_pow_left₀ bot_le h n

lemma powAdd (n m : ℕ) : A^(n+m) = A^n*A^m := pow_add A n m

lemma powZeroEx : A^(0:ℕ) = 1 := pow_zero A

lemma powOneEx : A^(1:ℕ) = A := pow_one A

lemma splitLE (h : positive n) : A ^ n ≤ ghost A n * A :=
  (by rw [ghost, ← pow_succ, show n.pred + 1 = n from Nat.succ_pred_eq_of_pos h])

lemma splitGE (h : positive n) : ghost A n * A ≤ A ^ n :=
  (by rw [ghost, ← pow_succ, show n.pred + 1 = n from Nat.succ_pred_eq_of_pos h])

end

meta section
open Lean

def pos (n : Expr) : Asm Wire :=
  prop (mkApp (mkConst ``positive) n)

/-- Partial splitting of a normalized exponent. -/
def summands? (n : Expr) : Option (Expr × Expr) :=
  if n.isAppOfArity ``Nat.add 2 then some (n.appFn!.appArg!, n.appArg!)
  else if let .lit (.natVal k) := n then
    if k >= 2 && k <= 32 then
      let b := if k <= 6 then 1 else k/2
      some (mkRawNatLit (k-b), mkRawNatLit b)
    else none
  else none

def freePower (a b : Node) (n : Expr) : Asm Unit := do
  let p := #[a.val,n]
  modifyQueue fun q => { q with powers := q.powers.push (a,n,b) }
  diagRule b a (← app ``powerDiag p)
  let z ← s0
  infer #[← le b z] (← le a z) (← app ``powZeroBack p)
  let o ← s1
  infer #[← le o a] (← le o b) (← app ``powOne p)

  -- Add proxy predecessor power, with its diagonal rule.
  let g ← node (← app ``ghost p)
  diagRule g a (← app ``ghostDiag p)
  let x ← sMul g a
  let hn ← pos n
  if let .lit (.natVal k) := n then
    if k > 0 then
      «assert» hn (mkApp (mkConst ``positiveLit) (mkRawNatLit (k-1)))
  infer #[hn] (← le b x) (← app ``splitLE p)
  infer #[hn] (← le x b) (← app ``splitGE p)

partial def sPow (a : Node) (n : Expr) : Asm Node := do
  node (← app ``s_pow #[a.val,n]) fun b => do
    if let some (u,v) := summands? n then
      asProd b (← sPow a u) (← sPow a v) (← app ``powAdd #[a.val,u,v])
    else if n == mkRawNatLit 0 then
      equate b (← s1) (← app ``powZeroEx #[a.val])
    else if n == mkRawNatLit 1 then
      equate b a (← app ``powOneEx #[a.val])
    else freePower a b n

def finishPowers : Asm Unit := do
  let ps := (← get).layout.queue.powers
  for (a,n,b) in ps do
    for (x,m,y) in ps do
      if b.i != y.i && n == m then
        infer #[← le a x] (← le b y) (← app ``powMono #[a.val,x.val,n])

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
