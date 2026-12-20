module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Stage

/-!
# Silk prover: proof extraction and DPLL
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

meta section
open Lean

structure Step where
  head : Expr
  deps : Array Triple := #[]
deriving Inhabited

/-- Recover a proof step in this orientation, from the preceding snapshot. -/
def recover (p : Problem) (xs : Array Nat) (t : Triple) : Option Step := Id.run do
  let g := p.g
  let a := t.a
  let b := t.b
  let c := t.c
  let node (d : Nat) := p.nodes[d]!
  -- pre
  let u := g.row xs[1]! a &&& g.column xs[b]! c
  if u != 0 then
    let d := u.log2
    return some ⟨mkApp (p.tri ``m_pre t) (node d), #[⟨a,1,d⟩,⟨d,b,c⟩]⟩
  -- post
  let v := g.row xs[a]! b &&& g.column xs[1]! c
  if v != 0 then
    let d := v.log2
    return some ⟨mkApp (p.tri ``m_post t) (node d), #[⟨a,b,d⟩,⟨d,1,c⟩]⟩
  if b == c then
    for e in p.rules.diag do
      if e.k == a && g.has xs e.d b b then
        return some ⟨mkApp4 (p.atF ``m_diag) (node a) (node b) (node e.d) e.pr,
          #[⟨e.d,b,b⟩]⟩
  for e in p.rules.join do
    if e.k == a && g.has xs e.d b c && g.has xs e.e b c then
      return some ⟨mkApp3 (p.tri ``m_join t) (node e.d) (node e.e) e.pr,
        #[⟨e.d,b,c⟩,⟨e.e,b,c⟩]⟩
  for e in p.rules.meet do
    if e.k == c && g.has xs a b e.d && g.has xs a b e.e then
      return some ⟨mkApp3 (p.tri ``m_meet t) (node e.d) (node e.e) e.pr,
        #[⟨a,b,e.d⟩,⟨a,b,e.e⟩]⟩
  for e in p.rules.prod do
    if e.k == a then
      for (n,d,j) in [(``m_prod,e.d,e.e), (``m_prod',e.e,e.d)] do
        let u := g.row xs[d]! b &&& g.column xs[j]! c
        if u != 0 then
          let k := u.log2
          return some ⟨mkApp4 (p.tri n t) (node d) (node j) (node k) e.pr,
            #[⟨d,b,k⟩,⟨j,k,c⟩]⟩
  for e in p.rules.div do
    if e.k == c then
      let u := g.column xs[a]! e.e &&& g.row xs[e.d]! b
      if u != 0 then
        let k := u.log2
        return some ⟨mkApp4 (p.tri ``m_div t) (node e.d) (node e.e) (node k) e.pr,
          #[⟨a,k,e.e⟩,⟨e.d,b,k⟩]⟩
  return none

inductive Ref where
  | sat (i : Nat)
  | triple (t : Triple)
deriving Inhabited, BEq, Hashable

/-- Body of type False with one free bvar for the opposite of
the literal over P. -/
def discharge (P : Expr) (pos : Bool) (body : Expr) : Expr :=
  if pos then
    match body with
    | .app (.bvar 0) arg =>
      if arg.hasLooseBVars then contra else arg
    | _ => contra
  else
    match body with
    | .app f (.bvar 0) =>
      if f.hasLooseBVars then neg else f
    | _ => neg
where
  neg := mkLambda `h .default P body
  contra := mkApp2 (mkConst ``Classical.byContradiction) P
    (mkLambda `h .default (mkNot P) body)

def initialProof (p : Problem) (t : Triple) : Expr :=
  if t.a == 0 then zero t.b
  else if t.b == 0 then p.swap t.flip (zero t.a)
  else if t.b == 1 then refl
  else p.swap t.flip refl
where
  zero (i : Nat) := mkApp2 (p.atF ``m_zero) p.nodes[i]! p.nodes[t.c]!
  refl := mkApp (p.atF ``m_refl) p.nodes[t.c]!

abbrev ReplayM := StateT (Std.HashMap Ref Expr) CoreM

partial def prove (p : Problem) (s : Stage) (goal : Ref) : ReplayM Expr := do
  if let some pr := (← get)[goal]? then return pr
  let pr ← Core.withIncRecDepth do
    match goal with
    | .sat i =>
      match s.facts[i]! with
      | .known _ (.explicit pr) => return pr
      | .known _ (.theory t) => prove p s (.triple t)
      | .known pos (.unit c) =>
        let args ← c.body.mapM fun l =>
          if l.i == i then pure (mkBVar 0) else prove p s (.sat l.i)
        return discharge (p.typeOf i) pos (c.make args)
      | .undecided => throwError "silk bug: undecided"
    | .triple t =>
      let some k := s.trace.findIdx? (p.g.has ·.rows t.a t.b t.c)
        | throwError "silk bug: triple"
      if k == 0 then return initialProof p t
      let ins := s.trace[k]!.inserted
      if !ins.isEmpty then
        let some (i,u) := ins.find? (fun w => w.2 == t || w.2 == t.flip)
          | throwError "silk bug: premise"
        let pr ← prove p s (.sat i)
        return if u == t then pr else p.swap u pr
      let xs := s.trace[k-1]!.rows
      match recover p xs t with
      | some step =>
        let ds ← step.deps.mapM fun u => prove p s (.triple u)
        return mkAppN step.head ds
      | none =>
        if t == t.flip || (recover p xs t.flip).isNone then
          throwError "silk bug: replay"
        return p.swap t.flip (← prove p s (.triple t.flip))
  modify (·.insert goal pr)
  return pr

def replay (p : Problem) (s : Stage) (c : Conflict) : ReplayM Expr := do
  match c with
  | .clause k =>
    let args ← k.body.mapM fun l => prove p s (.sat l.i)
    return k.make args
  | .theory t i =>
    return mkApp (← prove p s (.sat i)) (← prove p s (.triple t))

inductive Answer where
  | proved (pr : Expr) -- False
  | model (rows : Array Nat) (facts : Array Bool)
deriving Inhabited


partial def search (p : Problem) (s : Stage) : CoreM Answer := withIncRecDepth do
  match ← propagate p s with
  | .conflict s c => return .proved (← (replay p s c).run' {})
  | .stable s =>
    let some i := s.choice
      | return .model s.trace.back!.rows
          (s.facts.map (fun | .known b _ => b | _ => false))
    let x := mkFVar (← mkFreshFVarId)
    match ← search p (s.assign i true x) with
    | .model rows facts => return .model rows facts
    | .proved pr =>
      let body := pr.abstract #[x]
      if !body.hasLooseBVars then return .proved body
      search p (s.assign i false (discharge (p.typeOf i) false body))

def solve (p : Problem) : CoreM Answer := search p (Stage.initial p)

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
