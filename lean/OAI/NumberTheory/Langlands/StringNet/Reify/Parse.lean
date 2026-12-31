module

public import OAI.NumberTheory.Langlands.StringNet.Reify

/-!
# String tactic internals: parser
-/

public meta section

namespace OAI.NumberTheory.Langlands.StringNet.Reify

open Lean Meta

private def category (s : Fn) (c : Expr) : M Unit := do
  unless ← same s.src.val c do
    throwError "expected category{indentExpr s.src.val}\nnot{indentExpr c}"

/-- `unit := false` indicates a SemTensor head. -/
private def instanceOf (s : Fn) (c inst : Expr) (unit : Bool) : M Unit := do
  category s c
  let expected := if unit then s.src.inst else s.src.semi
  unless ← same expected inst do
    throwError "expected tensor instance{indentExpr expected}\nnot{indentExpr inst}"

private def identity (s : Fn) (c x : Expr) : M InstrId := do
  category s c
  let i ← slot s x
  emit i i .id

private def seq (i j : InstrId) : M InstrId := do
  let a ← instr i
  let b ← instr j
  unify a.tgt b.src
  emit a.src b.tgt (.seq i j)

private def tensor (i j : InstrId) : M InstrId := do
  let a ← instr i
  let b ← instr j
  emit (← pair a.src b.src) (← pair a.tgt b.tgt) (.tensor i j)

private def map (s f : Fn) (i : InstrId) : M InstrId := do
  let a ← instr i
  emit (← mapVar s f a.src) (← mapVar s f a.tgt) (.map f i)

private def viaIso (rev : Bool) (x y : Var) (t : Structural) : M InstrId :=
  if rev then emit y x (.structural rev t)
  else emit x y (.structural rev t)

private def structuralOrAtom (s : Fn) (x y g : Expr) (rev : Bool) : M InstrId := do
  let atom := emitAtom s (if rev then y else x) (if rev then x else y) (s.src.proj x y g rev)
  match_expr g with
  | SemTensor.tAssoc c i a b d =>
    instanceOf s c i false
    let u ← slot s a
    let v ← slot s b
    let w ← slot s d
    viaIso rev (← pair (← pair u v) w) (← pair u (← pair v w)) (.assoc u v w)
  | SemTensor.tBraid c i a b =>
    instanceOf s c i false
    let u ← slot s a
    let v ← slot s b
    viaIso rev (← pair u v) (← pair v u) (.braid u v)
  | Tensor.tLUnit c i a =>
    instanceOf s c i true
    let u ← slot s a
    viaIso rev (← pair (← one s) u) u (.lunit u)
  | Tensor.tRUnit c i a =>
    instanceOf s c i true
    let u ← slot s a
    viaIso rev (← pair u (← one s)) u (.runit u)
  | STFun.mul c d _ _ h a b =>
    let some f ← hint? s c h Fn.st | atom
    category s d
    let u ← slot (s.push f) a
    let v ← slot (s.push f) b
    viaIso rev (← pair (← mapVar s f u) (← mapVar s f v))
      (← mapVar s f (← pair u v)) (.mul f u v)
  | TFun.unit c d _ _ h =>
    let some f ← hint? s c h Fn.val | atom
    category s d
    viaIso rev (← one s) (← mapVar s f (← one (s.push f))) (.unit f)
  | _ => atom

mutual

/-- The supplied objects type the arrow and are used when treating it as atomic.
We parse recognized heads using the arguments on the expression itself, so as not
to rely on injectivity of the morphism family or object operations. -/
private partial def arrow (s : Fn) (x y g : Expr) : M InstrId := withIncRecDepth do
  checkSystem "strings"
  let g := head g
  match_expr g with
  | aid c a => identity s c a
  | Mor.seq c a b d h k =>
    category s c
    seq (← arrow s a b h) (← arrow s b d k)
  | SemTensor.tMap c i a b d e h k =>
    instanceOf s c i false
    tensor (← arrow s a b h) (← arrow s d e k)
  | IsoA.hom c a b h =>
    category s c
    iso s a b h false
  | IsoA.inv c a b h =>
    category s c
    iso s a b h true
  | AF.map c d h a b k =>
    let some f ← hint? s c h Fn.af | emitAtom s x y g
    category s d
    map s f (← arrow (s.push f) a b k)
  | _ => emitAtom s x y g

private partial def iso (s : Fn) (x y g : Expr) (rev : Bool) : M InstrId := withIncRecDepth do
  checkSystem "strings"
  let g := head g
  match_expr g with
  | IsoA.refl c a => identity s c a
  | IsoA.mk c a b h k _ _ =>
    category s c
    if rev then arrow s b a k else arrow s a b h
  | IsoA.symm c a b h =>
    category s c
    iso s a b h (!rev)
  | IsoA.trans c a b d h k =>
    category s c
    if rev then seq (← iso s b d k rev) (← iso s a b h rev)
    else seq (← iso s a b h rev) (← iso s b d k rev)
  | IsoA.tensor c i a b d e h k =>
    instanceOf s c i false
    tensor (← iso s a b h rev) (← iso s d e k rev)
  | AF.iso c a b d h k =>
    let some f ← hint? s c h Fn.af | structuralOrAtom s x y g rev
    category s d
    map s f (← iso (s.push f) a b k rev)
  | _ => structuralOrAtom s x y g rev

end

def reify (cfg : Config) (c : Cat) (x y lhs rhs : Expr) : MetaM Program := do
  let action : M Program := do
    let s := Fn.root c
    finish (← arrow s x y lhs) (← arrow s x y rhs)
  (action.run cfg).run' {}

end OAI.NumberTheory.Langlands.StringNet.Reify
