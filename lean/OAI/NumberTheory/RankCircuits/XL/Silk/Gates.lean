module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Packages

/-!
# Silk prover: logical connectives and comparisons
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable (p q : Prop)
lemma mp (h : p → q) : p → q := h
lemma imp1 (h : ¬p) : p → q := fun a => (h a).elim
lemma imp2 (h : q) : p → q := fun _ => h
lemma select (h : p ∨ q) (n : ¬q) : p := h.resolve_right n
lemma ff (h : False) : False := h

variable {F : Type*} [Field F]
lemma eqSpan (A B : Span F) : A ≤ B → B ≤ A → A = B := le_antisymm
lemma eqEl (x y : F) : van (x-y) ↔ x = y := sub_eq_zero

lemma subfieldLe (k l : Subfield F) : subfield k ≤ subfield l ↔ k ≤ l :=
  ⟨fun h _ a => mem_subfield.mp (h (mem_subfield.mpr a)),
   fun h _ a => mem_subfield.mpr (h (mem_subfield.mp a))⟩

lemma zeroNat (n : ℕ) : ¬positive n ↔ n = 0 := by simp [positive]
end

meta section
open Lean

def truth : Asm Wire :=
  prop (mkConst ``True) fun w => assert w (mkConst ``True.intro)

def falsity : Asm Wire :=
  prop (mkConst ``False) fun w => refute #[w] (mkConst ``ff)

def both (a b : Wire) : Asm Wire :=
  prop (mkAnd a.type b.type) fun w =>
    fields w ``And #[a,b] (mkApp2 (mkConst ``And.intro) a.type b.type)

def either (a b : Wire) : Asm Wire :=
  prop (mkOr a.type b.type) fun w => do
    infer #[a] w (inst ``Or.inl)
    infer #[b] w (inst ``Or.inr)
    infer #[w,b.neg] a (inst ``select)
where inst n := mkApp2 (mkConst n) a.type b.type

def arrow (a b : Wire) : Asm Wire :=
  prop (mkForall `_ .default a.type b.type) fun w => do
    infer #[a.neg] w (inst ``imp1)
    infer #[b] w (inst ``imp2)
    infer #[w,a] b (inst ``mp)
where inst n := mkApp2 (mkConst n) a.type b.type

def iffGate (a b : Wire) : Asm Wire :=
  prop (mkApp2 (mkConst ``Iff) a.type b.type) fun w => do
    fields w ``Iff #[← arrow a b, ← arrow b a]
      (mkApp2 (mkConst ``Iff.intro) a.type b.type)

def Fiber.span (f : Fiber) : Expr := f.atF ``Span

def Fiber.eq (f : Fiber) (ty x y : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [f.level.succ]) ty x y

def sEq (a b : Node) : Asm Wire := do
  let f ← read
  let p := #[a.val,b.val]
  prop (f.eq f.span a.val b.val) fun w => do
    let x ← le a b
    let y ← le b a
    infer #[x,y] w (← app ``eqSpan p)
    infer #[w] x (← app ``eqL p)
    infer #[w] y (← app ``eqR p)

def eEq (x y : El) : Asm Wire := do
  if y.val.isAppOf ``cz then return ← vanishes x
  let f ← read
  let d ← eSub x y
  return (← vanishes d).convert (f.eq f.F x.val y.val)
    (← app ``eqEl #[x.val,y.val])

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
