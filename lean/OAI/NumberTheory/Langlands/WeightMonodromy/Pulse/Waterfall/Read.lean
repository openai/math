module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Sign

/-!
# Recognizing waterfall expressions and the triangular domain
-/

public meta section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall

open Lean Meta

def cast (n : Expr) : Expr :=
  mkApp3 (mkConst ``Nat.cast [.zero]) (mkConst ``Real) (mkConst ``Real.instNatCast) n

inductive Op
  | atom | lit (n : Nat) | cast | neg | inv | add | mul | sub | div | pow (n : Nat)
  deriving Inhabited

structure Val where
  e : Expr
  nat : Bool
  /-- mask of atoms used -/
  deps : Nat
  /-- is an atom (possibly after cast) -/
  leaf : Bool
  op : Op
  args : Array Val := #[]
  deriving Inhabited

def Val.real (a : Val) := if a.nat then cast a.e else a.e

inductive Cmp | le | lt | eq deriving Inhabited

inductive Goal
  | cmp (op : Cmp) (a b : Val)
  | pair (p q : Expr) (l r : Goal)
  deriving Inhabited

def Goal.deps : Goal → Nat
  | .cmp _ a b => a.deps ||| b.deps
  | .pair _ _ l r => l.deps ||| r.deps

structure Fact where
  endpoint : Val
  le : Expr
  lt : Option Expr

/-- Atom spec; earlier lower bounds retained to certify nonneg/pos. -/
structure Spec where
  e : Expr
  nat : Bool
  lo : List Fact := []
  hi : Option Fact := none
  eq : Option (Val × Expr) := none
  deriving Inhabited

def Spec.real (a : Spec) := if a.nat then cast a.e else a.e

namespace Reader

structure Deck where
  specs : Array Spec := #[]
  groups : Std.HashMap (Name × Bool) (List Nat) := {}
  cache : Std.HashMap Expr Val := {}

abbrev ReadM := StateRefT Deck MetaM

def key (e : Expr) : Name :=
  match e.getAppFn with
  | .proj n i _ => n.num i
  | .const n _ => n
  | .fvar i => i.name
  | _ => .anonymous

def index (e : Expr) (nat : Bool) : ReadM Nat := do
  let k := (key e, nat)
  let group := (← get).groups.getD k []
  for i in group do
    if ← isDefEq e (← get).specs[i]!.e then return i
  let i := (← get).specs.size
  modify fun s =>
    { s with specs := s.specs.push { e, nat }, groups := s.groups.insert k (i :: group) }
  return i

/-- Unfold one step for head recognition. Propositions don't need
explicit unfolding lists. Similar to `OAI.Analysis.Langlands.Growth.Front.step?`. -/
def step? (e : Expr) (prop := false) : MetaM (Option Expr) := do
  match e.getAppFn with
  | .lam .. => return if e.isApp then some e.headBeta else none
  | .mdata _ f => return some (mkAppN f e.getAppArgs)
  | .letE _ _ v b _ => return some (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .fvar i =>
    let some v := (← i.getDecl).value? | return none
    return some (mkAppN (← instantiateMVars v) e.getAppArgs)
  | f@(.proj ..) => return (← reduceProj? f).map (mkAppN · e.getAppArgs)
  | .const .. => unfoldDefinition? e prop
  | _ => return none

def literal? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => e.nat?

def atom (e : Expr) (nat : Bool) : ReadM Val := do
  let i ← index e nat
  return ⟨e, nat, 1 <<< i, true, .atom, #[]⟩

partial def parse (e : Expr) (nat : Bool) : ReadM Val := do
  if let some v := (← get).cache[e]? then return v
  let v ← withIncRecDepth (visit e nat)
  modify fun s => { s with cache := s.cache.insert e v }
  return v
where
  visit (e : Expr) (nat : Bool) := do
    if let some n := literal? e then
      return ⟨e, nat, 0, false, .lit n, #[]⟩
    let un op (x : Expr) := do
      let a ← parse x nat
      pure ⟨e, nat, a.deps, false, op, #[a]⟩
    let bin op (x y : Expr) := do
      let a ← parse x nat
      let b ← parse y nat
      pure ⟨e, nat, a.deps ||| b.deps, false, op, #[a, b]⟩
    let ofNatArg (x : Expr) : ReadM Val := do
      if nat then atom e nat else
        let a ← parse x true
        return ⟨e, false, a.deps, a.leaf, .cast, #[a]⟩
    match_expr e with
    | Nat.succ x => bin .add x (mkNatLit 1)
    | Nat.zero => return ⟨e, true, 0, false, .lit 0, #[]⟩
    | Nat.cast _ _ x => ofNatArg x
    | NatCast.natCast _ _ x => ofNatArg x
    | Neg.neg _ _ x => if nat then atom e nat else un .neg x
    | Inv.inv _ _ x => if nat then atom e nat else un .inv x
    | HAdd.hAdd _ _ _ _ x y => bin .add x y
    | HMul.hMul _ _ _ _ x y => bin .mul x y
    | HSub.hSub _ _ _ _ x y => if nat then atom e nat else bin .sub x y
    | HDiv.hDiv _ _ _ _ x y => if nat then atom e nat else bin .div x y
    | HPow.hPow _ t _ _ x y =>
      if t.consumeMData.isConstOf ``Nat then
        if let some n := literal? y then return ← un (.pow n) x
      atom e nat
    | _ =>
      if let some e' ← step? e then
        return { (← parse e' nat) with e }
      atom e nat

partial def parseGoal (g : Expr) : ReadM Goal := withIncRecDepth do
  let cmp (op : Cmp) (t x y : Expr) := do
    let nat ← if t.isConstOf ``Real then pure false else if t.isConstOf ``Nat then pure true
      else if ← isDefEq t (mkConst ``Real) then pure false
      else if ← isDefEq t (mkConst ``Nat) then pure true
      else throwError "expected ℝ or ℕ, got {t}"
    pure (Goal.cmp op (← parse x nat) (← parse y nat))
  match_expr g with
  | And p q => return .pair p q (← parseGoal p) (← parseGoal q)
  | LE.le t _ x y => cmp .le t x y
  | LT.lt t _ x y => cmp .lt t x y
  | GE.ge t _ x y => cmp .le t y x
  | GT.gt t _ x y => cmp .lt t y x
  | Eq t x y => cmp .eq t x y
  | Nat.le x y => cmp .le (mkConst ``Nat) x y
  | Nat.lt x y => cmp .lt (mkConst ``Nat) x y
  | _ =>
    let some g' ← step? g true | throwError "expected comparison or conjunction, got {g}"
    parseGoal g'

/-- Determine the atom to bind. -/
def bindFact (a b : Val) (f : Bool → Val → Spec → Spec) : ReadM Unit := do
  if b.leaf && a.deps < b.deps then
    modify fun s => { s with specs := s.specs.modify b.deps.log2 (f true a) }
  else if a.leaf && b.deps < a.deps then
    modify fun s => { s with specs := s.specs.modify a.deps.log2 (f false b) }
  else
    let deps := a.deps ||| b.deps
    let note : MessageData ←
      if deps == 0 then pure "neither side uses atoms"
      else pure m!"last atom: {(← get).specs[deps.log2]!.e}"
    throwError "expected triangular bound between\n  {a.e} and\n  {b.e}\n{note}"

def fact (a b : Val) (le : Expr) (lt : Option Expr := none) : ReadM Unit :=
  bindFact a b fun lo e v =>
    if lo then { v with lo := ⟨e, le, lt⟩ :: v.lo }
    else { v with hi := some ⟨e, le, lt⟩ }

def facts (h : Expr) : Goal → ReadM Unit
  | .pair _ _ l r => do
    facts (.proj ``And 0 h) l
    facts (.proj ``And 1 h) r
  | .cmp op a b =>
    let up (n) := if a.nat then useThm n #[a.e, b.e, h] else h
    match op with
    | .le => fact a b (up ``up_le)
    | .lt =>
      let lt := up ``up_lt
      fact a b (useThm ``weaken #[a.real, b.real, lt]) (some lt)
    | .eq =>
      let pf := up ``up_eq
      bindFact a b fun lo e v =>
        { v with eq := some (e, if lo then useThm ``turn #[a.real, b.real, pf] else pf) }

end Reader

def ground (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "waterfall unresolved expression metavariable"
  return e

def readProblem (defs : NameSet) (hs : Array Expr) (g : Expr) : MetaM (Goal × Array Spec) := do
  let hs ← hs.mapM fun h => do
    let h ← ground h
    return (h, ← ground (← inferType h))
  let g ← ground g
  let go : Reader.ReadM Goal := do
    for (h, t) in hs do Reader.facts h (← Reader.parseGoal t)
    Reader.parseGoal g
  let (r, d) ← withNewMCtxDepth <| withFreshCache <|
    withConfig (fun _ => { transparency := .reducible, zetaDelta := true }) <|
    withCanUnfoldPred
      (fun c i => if defs.contains i.name then return true else canUnfoldDefault c i)
      (go.run {})
  return (r, d.specs)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall
