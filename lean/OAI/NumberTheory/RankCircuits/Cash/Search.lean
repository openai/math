module

public meta import OAI.NumberTheory.RankCircuits.Cash.LP

/-!
Heuristic proof search.

Main idea: pick a finite list of "factors", mainly subexpressions
in the problem. Saturate signs of these factors w.r.t. linear reasoning + rules:
square ≥ 0; can multiply two proven signed factors; can multiply a proven zero
factor by any factor. Often restrict to selected pairs of factors: important
heuristic that uses the monomial supports. There are also binary clauses (e.g.
for max). Use for propagation, also split with dependency backtracking. At final tier
can split factors on signs too.

We rarely have to run expensive sign probing to full saturation before a goal
is solved.

We work up through "tiers" of increasing effort to solve common problems more
quickly. The search can require some repetition across tiers. We reuse
information at root, but not within branches.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash

open Lean Proof

structure Clause where
  a : Lit
  b : Lit
  pf : Build Expr   -- or
deriving Inhabited

structure Problem where
  facts : Array Fact := #[]
  clauses : Array Clause := #[]
  /-- Extra seeds for factors, in addition to facts & clause literals -/
  seeds : Array Vec := #[]
  edges : Array (Vec × Vec) := #[]

namespace Search

/-- Sign information at monic p: proof about p or about -p.
In Eq case at p. -/
structure Sign where
  f : Fact
  neg : Bool
deriving Inhabited

def Sign.done (a : Sign) : Bool := a.f.kind != .ge
def Sign.eq (a : Sign) : Bool := a.f.kind == .eq

/-- Rescale sign for positive or negative multiple. -/
def Sign.scale (a : Sign) (r : Rat) : Sign :=
  if a.eq then ⟨a.f.scale r, false⟩
  else if r < 0 then ⟨a.f.scale (-r), !a.neg⟩ else ⟨a.f.scale r, a.neg⟩

/-- Is literal about same or negated polynomial implied? -/
def Sign.implies (a : Sign) (k : Kind) (neg := false) : Bool :=
  match k with
  | .eq => a.eq
  | .gt => a.neg == neg && a.f.kind == .gt
  | .ge => a.eq || a.neg == neg

/-- Is literal about same or negated polynomial contradicted? -/
def Sign.excludes (a : Sign) (k : Kind) (neg := false) : Bool :=
  match k with
  | .eq => a.f.kind == .gt
  | .gt => a.implies .ge (!neg)
  | .ge => a.implies .gt (!neg)

/-- Proof of contradiction given a fact that is excluded. -/
def Sign.clash (a : Sign) (f : Fact) : Cert :=
  if a.neg then
    (f.plus a.f).absurd
  else if a.eq then
    (f.plus (a.f.scale (-1))).absurd
  else
    ((f.scale (-1)).plus a.f).absurd

structure State where
  lp : LP.State := {}
  signs : PersistentHashMap Vec Sign := {}
  updates : Nat := 0
  /-- Product progress: low bit = square or weak derived, high bit = strong. -/
  prod : PersistentArray Nat := {}
deriving Inhabited

def initial : State :=
  { signs := ({} : PersistentHashMap Vec Sign).insert 0 ⟨Fact.zero, false⟩ }

def excl? (s : State) (a : Lit) : Option Sign :=
  let (p, c) := a.p.monic
  if let some f := s.signs.find? p then
    if f.excludes a.kind (c < 0) then some (f.scale c) else none
  else none

/--
Add fact if sign new; unless already an LP consequence, add also to LP.
Sign updates are monotone as long as LP remains feasible. For performance,
LP uses original scales and facts.
-/
def learn (s : State) (fact : Fact) (entailed := false) : Work State := do
  spend (2*fact.p.size)
  let (p, c) := fact.p.monic
  let old := s.signs.find? p
  if old.any (·.implies fact.kind (c < 0)) then return s
  let f := fact.memo (← mkFreshId)
  let s := if entailed then s else {s with lp := LP.push s.lp f}
  let mut sign := Sign.scale ⟨f, false⟩ c.inv
  if let some a := old then
    if a.done then return s
    if !sign.eq && a.neg != sign.neg then
      -- Merge opposite signs to equality
      let g := if a.neg then sign.f.bothEq a.f else a.f.bothEq sign.f
      sign := ⟨g.memo (← mkFreshId), false⟩
  return {s with signs := s.signs.insert p sign, updates := s.updates+1}

def resolve (c : Clause) (left : Bool) (x : Sign) : Fact :=
  let target := if left then c.b else c.a
  let clash := x.clash ⟨if left then c.a else c.b, {pf := pure (.bvar 0)}⟩
  ⟨target, ⟨do
    let a ← c.a.prop
    let b ← c.b.prop
    let n := if left then ``Or.resolve_left else ``Or.resolve_right
    return mkApp4 (mkConst n) a b (← c.pf)
      (mkLambda `h .default (if left then a else b) (← clash.pf)), x.f.deps⟩⟩

def propClause (s : State) (c : Clause) : Work State := do
  spend (1+c.a.p.size+c.b.p.size)
  if let some x := excl? s c.a then return ← learn s (resolve c true x)
  if let some x := excl? s c.b then return ← learn s (resolve c false x)
  return s

/-- Pair `p, q` to try. `diag` indicates p=q. -/
structure Pair where
  p : Vec
  q : Vec
  diag : Bool
deriving Inhabited

/-- Produce upgraded product constraint if possible. -/
def genProd? (s : State) (a : Pair) (stage : Nat) : Work (Option Fact) := do
  let x := s.signs.find? a.p
  if let some f := x then
    if f.eq then
      spend (a.p.size*a.q.size*2)
      return some (f.f.timesEq a.q)
  if a.diag then
    if let some f := x then
      if f.done then
        spend (a.p.size*a.q.size*2)
        return some (f.f.times f.f)
    if stage == 0 then
      spend (a.p.size*a.q.size*2)
      return some (Fact.sq a.p)
    return none
  if let some g := s.signs.find? a.q then
    if g.eq then
      spend (a.p.size*a.q.size*2)
      return some (g.f.timesEq a.p)
    if let some f := x then
      if stage == 0 || (f.done && g.done) then
        spend (a.p.size*a.q.size*2)
        return some (f.f.times g.f)
  return none

def propProd (pairs : Array Pair) (s : State) : Work State := do
  let mut s := s
  spend pairs.size
  while s.prod.size < pairs.size do
    s := {s with prod := s.prod.push 0}
  for i in [:pairs.size] do
    let stage := s.prod[i]!
    if stage < 2 then
      if let some fact ← genProd? s pairs[i]! stage then
        let stage := if fact.kind == .ge then 1 else 2
        s := {s with prod := s.prod.set i stage}
        s ← learn s fact
  return s

def propProbe (ps : Array Vec) (s : State) (full : Bool) : Work State := do
  let mut s := s
  for p in ps do
    spend p.size
    for neg in [false, true] do
      let old := s.signs.find? p
      if old.any Sign.done then continue
      let already := old.any fun a => a.neg == neg
      let (res, lp) ← LP.probe s.lp (if neg then -p else p) full already
      s := {s with lp}
      if let some r := res then
        s ← learn s (← LP.prove s.lp r) true
  return s

structure Plan where
  clauses : Array Clause
  pairs : Array Pair
  query : Array Vec
  fullProbe : Bool := false

def saturate (cfg : Plan) (s : State) : Work (Except Cert State) := do
  let mut s := s
  repeat
    Core.checkSystem "cash propagation"
    let t := s.updates
    for c in cfg.clauses do
      s ← propClause s c
    s ← propProd cfg.pairs s
    match ← LP.repair s.lp with
    | .error proof => return .error proof
    | .ok lp => s := {s with lp}
    s ← propProbe cfg.query s (cfg.fullProbe && t == s.updates)
    if t == s.updates then break
  return .ok s

def sat (s : State) (a : Lit) : Bool :=
  let v := LP.eval s.lp a.p
  match a.kind with
  | .eq => v == 0
  | .ge => 0 ≤ v
  | .gt => 0 < v

/-- Split on p (positive, or nonnegative). -/
def signClause (p : Vec) (strict : Bool) : Clause :=
  let q := -p
  let k := if strict then Kind.gt else .ge
  let l := if strict then Kind.ge else .gt
  ⟨⟨p, k⟩, ⟨q, l⟩, do
    ap (if strict then ``branchStrong else ``branchWeak) #[← vl p, ← vl q, ← addOk p q]⟩

/-- Split to address a product whose model sign is inconsistent with
the model signs of its factors: try to enforce two signs we can multiply
to conflict with that value. -/
def signChoice? (s : State) (a : Pair) : Work (Option Clause) := do
  let f := s.signs.find? a.p
  let g := s.signs.find? a.q
  if f.any Sign.eq || g.any Sign.eq || (f.any Sign.done && g.any Sign.done) then return none
  spend (a.p.size*a.q.size)
  let x := LP.eval s.lp a.p
  let y := LP.eval s.lp a.q
  let z := a.p.fold (fun t m b =>
    a.q.fold (fun t n c => t + b*c*(LP.cell s.lp (m+n)).y) t) 0
  let strict := z == 0
  let want : Kind := if strict then .gt else .ge
  let ok := fun (v : Rat) => if strict then decide (v > 0) else decide (v ≥ 0)
  for i in [false, true] do
    if ok (if i then -x else x) then
      for j in [false, true] do
        if ok (if j then -y else y) && !ok (if i == j then z else -z) then
          if !f.any (·.implies want i) then return some (signClause (if i then -a.p else a.p) strict)
          if !g.any (·.implies want j) then return some (signClause (if j then -a.q else a.q) strict)
          throwError "cash: internal error (violation after saturation)"
  return none

def pick? (cfg : Plan) (s : State) (signSplits : Bool) : Work (Option Clause) := do
  for c in cfg.clauses do
    if !sat s c.a && !sat s c.b then return some c
  if signSplits then
    for a in cfg.pairs do
      if let some c ← signChoice? s a then return some c
  return none

def assumeLit (a : Lit) (x : Expr) (d : Nat) : Fact :=
  ⟨a, ⟨pure x, 1 <<< d⟩⟩

def joinBranches (c : Clause) (d : Nat) (x y : Expr) (f g : Cert) : Cert :=
  ⟨do
    let a ← c.a.prop
    let b ← c.b.prop
    return mkApp6 (mkConst ``Or.elim) a b (mkConst ``False) (← c.pf)
      (mkLambda `h .default a ((← f.pf).abstract #[x]))
      (mkLambda `h .default b ((← g.pf).abstract #[y])),
   (f.deps ||| g.deps) &&& ((1 <<< d) - 1)⟩

structure Failure where
  leaf : State
  outOfSplits : Bool
deriving Inhabited

/-- Split after saturation. -/
partial def split (cfg : Plan) (signSplits : Bool) (d fuel : Nat) (s : State) :
    Work (Except Failure (Nat × Cert)) := do
  let some c ← pick? cfg s signSplits | return .error ⟨s, false⟩
  if fuel == 0 then return .error ⟨s, true⟩
  let x := Expr.fvar (← mkFreshFVarId)
  match ← branch c.a x (fuel-1) with
  | .error e => return .error e
  | .ok (fuel', f) =>
    if !f.deps.testBit d then return .ok (fuel', f)
    let y := Expr.fvar (← mkFreshFVarId)
    match ← branch c.b y fuel' with
    | .error e => return .error e
    | .ok (fuel'', g) =>
      if !g.deps.testBit d then return .ok (fuel'', g)
      return .ok (fuel'', joinBranches c d x y f g)
where
  branch (a : Lit) (x : Expr) (n : Nat) : Work (Except Failure (Nat × Cert)) := do
    let s ← learn s (assumeLit a x d)
    match ← saturate cfg s with
    | .error f => return .ok (n, f)
    | .ok s => split cfg signSplits (d+1) n s

/-! ### Pair planner -/

structure Index where
  factors : Array Vec := #[]
  ids : Std.HashMap Vec Nat := {}
  pairs : Array Pair := #[]
  included : Std.HashSet (Nat × Nat) := {}

namespace Index

def seed (s : Index) (p : Vec) : Index :=
  if p.asConst?.isSome then s
  else
    let p := p.monic.1
    if s.ids.contains p then s else
      {s with ids := s.ids.insert p s.factors.size, factors := s.factors.push p}

def edge (i j : Nat) (s : Index) : Work Index := do
  spend 1
  let k := (min i j, max i j)
  if s.included.contains k then return s
  Core.checkSystem "cash edges"
  if s.pairs.size > 50000 then
    throwError "cash: too many candidate products; try 'only' or fewer tiers"
  let a : Pair := ⟨s.factors[i]!, s.factors[j]!, i==j⟩
  return {s with pairs := s.pairs.push a, included := s.included.insert k}

def start (w : Problem) : Work Index := do
  let s := w.facts.foldl (fun s f => s.seed f.p) {}
  let s := w.clauses.foldl (fun s c => (s.seed c.a.p).seed c.b.p) s
  let mut s := w.seeds.foldl seed s
  for (p, q) in w.edges do
    s := (s.seed p).seed q
    if let some i := s.ids[p.monic.1]? then
      if let some j := s.ids[q.monic.1]? then
        s ← edge i j s
  return s

def cross (s : Index) : Work Index := do
  let mut s := s
  for i in [:s.factors.size] do
    for j in [:i+1] do
      s ← edge i j s
  return s

/--
Touch: try all pairs with a pair of *nonconstant* terms multiplying to an
existing monomial.
-/
def touch (s : Index) : Work Index := do
  let mut uses : Std.HashMap Nat (List Nat) := {}
  for i in [:s.factors.size] do
    uses := s.factors[i]!.fold (fun u m _ =>
      if m == 0 then u else u.alter m fun l => some (i :: l.getD [])) uses
  let keys := uses.keysArray
  let mut s := s
  for t in keys do
    if Key.degree t ≤ 1 then continue
    spend (1+keys.size/8)
    for m in keys do
      if m+m ≤ t then
        if let some js := uses[t-m]? then
          for i in uses.getD m [] do
            for j in js do
              s ← edge i j s
  return s

end Index

/-- Pair/probe/branch search parameters. -/
structure Params where
  /-- Last tier to attempt (0–3). -/
  tier : Nat := 3
  probe : Bool := true
  signSplits : Bool := true
  splits : Nat := 24
  /-- Cap search effort (work units, not heartbeats). -/
  effort : Nat := 300000

initialize registerTraceClass `cash

/-- Attempt at one tier. -/
def attempt (tier : Nat) (s : State) (plan : Plan) (signSplits : Bool)
    (fuel : Nat) : Work (Except Cert (State × Failure)) := do
  trace[cash] "tier {tier}, pairs {plan.pairs.size}, probing {plan.query.size}, full {plan.fullProbe}"
  match ← saturate plan s with
  | .error f => return .error f
  | .ok s =>
    trace[cash] "root feasible: inequalities {s.lp.facts.size}, sign updates {s.updates}, pivots {s.lp.pivots}"
    match ← split plan signSplits 0 fuel s with
    | .ok (_, cert) => return .error cert
    | .error e => return .ok (s, e)

def run (w : Problem) (cfg : Params := {}) :
    Work (Except Failure Cert) := do
  let mut s ← learn initial (Fact.pos 1)
  for f in w.facts do s ← learn s f
  let last := min cfg.tier 3
  let mut idx : Index := {}
  for i in [:last+1] do
    let mut query := #[]
    if i > 0 then
      if i == 1 then idx ← Index.start w
      if i == 2 then idx ← idx.touch
      if i == 3 then idx ← idx.cross
      query := idx.factors
    else
      if !w.clauses.isEmpty then
        query := w.clauses.flatMap fun c => #[c.a.p.monic.1, c.b.p.monic.1]
    let final := i == last
    let plan := { clauses := w.clauses, pairs := idx.pairs, query,
                  fullProbe := cfg.probe && (i > 0 || final) }
    match ← attempt i s plan (final && cfg.signSplits) (if final then cfg.splits else min cfg.splits 5) with
    | .error f => return .ok f
    | .ok (s', e) =>
      if final then return .error e
      s := s'
  throwError "internal error: no cash tiers"

def search (w : Problem) (cfg : Params := {}) :
    CoreM (Except Failure Cert) := do
  let (r, k) ← run w cfg cfg.effort
  trace[cash] "search effort {cfg.effort - k}"
  return r
