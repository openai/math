module

public meta import OAI.NumberTheory.RankCircuits.Cash.L.Box

/-!
Finite-domain CDCL solver.

At a trail node:
* Propagate finite relations on current domains (union-of-boxes constraints).
* Communicate results (excluding disequalities) to LP. Restore feasibility,
  probe for LP consequences. Only weak propagation needed; we have clause
  learning.
* Check for sign model (evaluate in LP solution; a very weak heuristic).
* Split to address violations. Also keep activity per variable.
* On conflict, derive learned conflict clause (using first UIP),
  analyze backtrack level.

We use the LP to help propagation, for conflict reasons and for an actual
model. This is *not* assigning all signs and checking against LP at the end.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Lean Proof

/-- Witness in the trail (non-root). -/
structure Entry where
  id : Nat
  level : Nat
  d : Nat
  hyp : Expr
  p : Vec
  /-- Explanation in terms of earlier entries (except decision). -/
  why : Cert
deriving Inhabited

structure Node where
  level : Nat := 0
  /-- Evidence for current domain. -/
  sign : PersistentArray Ev := {}
  lp : LP.State := {}
  eqDone : Nat := 0
  trail : PersistentArray Entry := {}
  /-- pending boxes. -/
  pending : Nat := 0
  /-- all boxes up to here are known (need scheduling on domain changes only). -/
  synced : Nat := 0
  /-- units synced. -/
  units : Nat := 0
deriving Inhabited

abbrev Propagate := ExceptT Cert (StateT Node Work)

variable (db : DB)

@[inline] def domain (s : Node) (i : Nat) := s.sign[i]!.d

/-- Set strictly smaller nonempty domain; either the decision (why dummy) or certified. -/
def narrow (s : Node) (i d : Nat) (why : Cert) : Work Node := do
  let p := db.vars[i]!
  let (a, trail) ←
    if s.level == 0 then do
      let e : Ev := ⟨why,p,d⟩
      pure (e.memo (← mkFreshId), s.trail)
    else do
      let x := Expr.fvar (← mkFreshFVarId)
      pure (Ev.abstracted p d x (1 <<< s.trail.size), s.trail.push ⟨i,s.level,d,x,p,why⟩)
  spend (1+p.size)
  let lp ←
    if let some f := a.fact? then
      pure (LP.push s.lp (f.memo (← mkFreshId)))
    else pure s.lp
  let pending := db.watch[i]!.foldl (fun w j => w ||| (1 <<< j)) s.pending
  return { s with sign := s.sign.set i a, lp, trail, pending }

def assertD (i : Nat) (a : Ev) : Propagate Unit := do
  let s ← get
  let b := s.sign[i]!
  if subMask b.d a.d then return
  let c := a.meet b
  if c.d == 0 then throwThe Cert c.bot
  set (← narrow db s i c.d c.toCert)

/-- Last synced boxes tracks across backtracking, to replay learned
constraints. Can also extend DB on the fly (between nodes). -/
def sync : Propagate Unit := do
  let s ← get
  let mut sign := s.sign
  while sign.size < db.vars.size do sign := sign.push (Ev.top db.vars[sign.size]!)
  set { s with sign, synced := db.boxes.size, units := db.units.size,
               pending := s.pending ||| ((1 <<< db.boxes.size) - (1 <<< s.synced)) }
  for j in [s.units:db.units.size] do
    let (i,a) := db.units[j]!
    assertD db i a

@[inline] def possible (s : Node) (b : Box) : Nat :=
  b.rs.foldl (fun c r => c &&& r.allows (domain s r.id)) b.full

/-- Enlarge domains while keeping incompatible, greedily from last row to first.
Assumes overall intersection empty. -/
def grow (b : Box) (ds : Array Nat) : Array Nat := Id.run do
  let mut c := b.full
  let mut before := #[]
  for r in b.rs, d in ds do
    before := before.push c
    c := c &&& r.allows d
  c := b.full
  let mut ds := ds
  for k in [:b.rs.size] do
    let i := b.rs.size - 1 - k
    let r := b.rs[i]!
    let d := complD (r.pull (c &&& before[i]!))
    ds := ds.set! i d
    c := c &&& r.allows d
  return ds

/-- Incompatible conflict with simple dependency pruning. -/
def explain (b : Box) (es : Array Ev) : Cert :=
  b.conflict <| es.zipWith (fun e d => if d == topMask then Ev.top e.p else e) (grow b (es.map Ev.d))

def propagateBox (b : Box) : Propagate Unit := do
  let s ← get
  let c := possible s b
  spend (1+b.rs.size)
  if c == 0 then throwThe Cert <| explain b (b.rs.map (s.sign[·.id]!))
  for idx in [:b.rs.size] do
    let r := b.rs[idx]!
    if !subMask (domain s r.id) (r.pull c) then
      let mut m := b.full
      for j in [:b.rs.size] do
        if j != idx then
          let t := b.rs[j]!
          m := m &&& t.allows (domain s t.id)
      -- Signs excluded by all other rows (some were still in domain).
      let d := complD (r.pull m)
      let p := db.vars[r.id]!
      let x := Expr.fvar (← mkFreshFVarId)
      let clash := explain b <| (b.rs.map (s.sign[·.id]!)).set! idx (.abstracted p d x)
      assertD db r.id (Ev.learn p d x clash)
      return

def propagate : Propagate Unit := do
  repeat
    let p := (← get).pending
    if p == 0 then return
    let k := Key.low p
    modify fun s => {s with pending := p - k}
    propagateBox db db.boxes[k.log2]!

def restore : Propagate Unit := do
  match ← LP.repair (← get).lp with
  | .error c => throwThe Cert c
  | .ok lp => modify ({· with lp})

@[inline] def singleton (d : Nat) := d == 1 || d == 2 || d == 4

/-- Insert equalities in the basis. Zero primal movement.
This helps derive all linear equalities as propagations. -/
def eqBasis : Propagate Unit := do
  let s ← get
  let mut lp := s.lp
  for i in [s.eqDone:lp.facts.size] do
    let f := LP.fact lp i
    if f.kind == .eq then
      let r ← LP.row lp f.p
      if let some (k,a) := LP.pick lp r true false <|> LP.pick lp r false false then
        lp ← LP.pivot lp k (LP.cell lp k).col i r a 0
  set {s with lp, eqDone := lp.facts.size}

/-- Implied domain for row expressed as combination on basis. -/
def infer (s : LP.State) (p : Vec) : Nat :=
  p.fold (fun d k c =>
    if d == topMask then d
    else
      match (LP.cell s k).con with
      | none => topMask
      | some j =>
        match (LP.fact s j).kind with
        | .eq => d
        | .gt =>
          if c < 0 then
            if d &&& 1 != 0 then topMask else 2
          else if d &&& 2 != 0 then topMask else 1
        | .ge =>
          if c < 0 then
            if d &&& 1 != 0 then topMask else if d == 2 then 2 else 6
          else if d &&& 2 != 0 then topMask else if d == 1 then 1 else 5) 4

def quick (i : Nat) : Propagate Bool := do
  let s ← get
  let d := domain s i
  if singleton d then return false
  let p := db.vars[i]!
  if p.fold (fun a k _ => a || !s.lp.cells.contains k) false then return false
  let r ← LP.row s.lp p
  let t := infer s.lp r
  if subMask d t then return false
  if t == 2 || t == 6 then
    assertD db i <| (Ev.ofFact (← LP.prove s.lp (-r))).neg
  else assertD db i <| Ev.ofFact (← LP.prove s.lp r)
  return true

def saturate : Propagate Unit := do
  sync db
  let mut last := none
  repeat
    propagate db
    restore
    eqBasis
    let p := (← get).lp.pivots
    if last == some p then return
    spend db.vars.size
    for i in [:db.vars.size] do
      discard <| quick db i
    last := some p

def signBit (r : Rat) : Nat := if r == 0 then 4 else if r < 0 then 2 else 1

/-! ### Branching -/

/-- Activity by variable; lazy decay. -/
structure Heat where
  scores : Std.HashMap Nat (Nat × Nat) := {}
  step : Nat := 0

def Heat.age (h : Heat) : Nat := h.step / 8

def Heat.score (h : Heat) (i : Nat) : Nat :=
  if let some (a, s) := h.scores[i]? then s >>> (h.age - a) else 0

def Heat.bump (h : Heat) (i : Nat) : Heat :=
  { h with scores := h.scores.insert i (h.age, h.score i + 64) }

def Heat.next (h : Heat) : Heat := { h with step := h.step + 1 }

/-- Prefer high activity from conflicts, then low id. -/
def Heat.better (h : Heat) (i j : Nat) : Bool :=
  let a := h.score i
  let b := h.score j
  a > b || (a == b && i < j)

def offer (h : Heat) (best : Option (Nat × Nat)) (i d : Nat) : Option (Nat × Nat) :=
  if best.all (fun p => h.better i p.1) then some (i,d) else best

def choice (s : Node) (h : Heat) : Work (Option (Nat × Nat)) := do
  let mut best := none
  let mut fallback := none
  let mut model := #[]
  spend db.vars.size
  for i in [:db.vars.size] do
    let d := domain s i
    if singleton d then model := model.push d
    else
      let v := signBit (LP.eval s.lp db.vars[i]!)
      if d == 3 && v == 4 then
        fallback := offer h fallback i 1
        model := model.push 3
      else model := model.push v
  for b in db.boxes do
    spend (1+b.rs.size)
    if b.rs.foldl (fun c r => c &&& r.allows model[r.id]!) b.full == 0 then
      let ds := grow b <| b.rs.map (model[·.id]!)
      for r in b.rs, d in ds do
        let v := domain s r.id
        let d := d &&& v
        if d != v then best := offer h best r.id d
  -- Prefer very early disequalities (such as a negated equality target).
  if best.isSome || fallback.isSome then
    for i in [:min db.vars.size 3] do
      if domain s i == 3 then return some (i,1)
  return best <|> fallback

/-! ### Conflict analysis -/

/-- Close over the learned lemmas. Keeps the resolution DAG explicit
without nesting lambdas inside other resolution steps. The type of
a learned clause has no learned dependencies (only polynomial terms). -/
structure Learned where
  id : FVarId
  decl : Build (Expr × Expr)

def closeLearned (ls : List Learned) (pf : Build Expr) : Build Expr := do
  let body ← pf
  if ls.isEmpty then return body
  let mut used := Lean.collectFVars {} body
  let mut lemmas := []
  for l in ls do
    if used.fvarSet.contains l.id then
      let (t,p) ← l.decl
      used := Lean.collectFVars used p
      lemmas := (l.id,t,p) :: lemmas
  let mut binds := []
  let mut xs := #[]
  for (k,t,p) in lemmas do
    binds := (t,p.abstract xs) :: binds
    xs := xs.push (.fvar k)
  return binds.foldl (fun e (t,p) => .letE `h t p e true) (body.abstract xs)

def learnBox (k : FVarId) (core : Array Entry) (pf : Build Expr) : Box × Learned :=
  -- Abstracting core hypotheses gives a learned-clause proof.
  let decl : Build (Expr × Expr) := do
    let mut p := (← pf).abstract (core.map (·.hyp))
    let mut t := mkConst ``False
    for a in core.reverse do
      let d ← dom a.p a.d
      p := mkLambda `h .default d p
      t := mkForall `h .default d t
    return (t,p)
  let cl := nogood (core.map fun a => (a.id, a.d)) fun es => do
    return mkAppN (.fvar k) (← es.mapM (·.pf))
  (cl, ⟨k, decl⟩)

/-- Resolution at a conflict. Explanations are lists of dependencies
(trail bitsets), certifying one domain given earlier ones.
Find first UIP conflict (one restriction from final involved level).
Remaining restrictions are assumptions of new nogood.
-/
def analyze (s : Node) (conflict : Cert) (h : Heat) :
    Work (Except Cert ((Box × Learned) × Nat × Heat)) := do
  let mut used := conflict.deps
  if used == 0 then return .error conflict
  let mut removed := #[]
  let mut h := h.next
  let mut jump := 0
  repeat
    if used == 0 then
      -- Also handles resolutions that eliminate a level entirely.
      return .error { pf := resolve removed conflict }
    let i := used.log2
    let a := s.trail[i]!
    let rest := used ^^^ (1 <<< i)
    let level := if rest == 0 then 0 else s.trail[rest.log2]!.level
    if level < a.level then
      jump := level
      break
    spend 4
    h := h.bump a.id
    removed := removed.push a
    used := rest ||| a.why.deps
  -- Remaining assumptions (trail deps).
  let mut core := #[]
  while used != 0 do
    spend 4
    let i := used.log2
    let a := s.trail[i]!
    h := h.bump a.id
    core := core.push a
    used := used ^^^ (1 <<< i)
  return .ok (learnBox (← mkFreshFVarId) core (resolve removed conflict), jump, h)
where
  resolve (removed : Array Entry) (c : Cert) : Build Expr := do
    -- Substitute proofs for resolved trail witnesses, maintaining
    -- sharing within and between proofs.
    let mut xs := #[]
    let mut ps := #[]
    for a in removed.reverse do
      let p ← a.why.pf
      ps := ps.push (p.replaceFVars xs ps)
      xs := xs.push a.hyp
    return (← c.pf).replaceFVars xs ps

initialize registerTraceClass `lcash
initialize registerTraceClass `lcash.search

structure Unsolved where
  node : Node
  timeout : Bool

/-- Incremental solver state, kept at level zero for adding constraints. -/
structure BaseState where
  root : Node := {}
  heat : Heat := {}
  learned : List Learned := []

def runTier (start : BaseState) (depth limit : Nat) :
    Register (Except Cert (BaseState × Unsolved)) := do
  let mut s := start.root
  let mut heat := start.heat
  let mut ls := start.learned
  let mut stack : Array Node := #[]
  let mut choices := 0
  repeat
    spend 10
    let (r, t) ← (saturate (← get)).run s
    trace[lcash.search] "level {t.level} lp {t.lp.facts.size} pivots {t.lp.pivots} trail {t.trail.size}"
    match r with
    | .error c =>
      match ← analyze t c heat with
      | .error c => return .error { pf := closeLearned ls c.pf }
      | .ok ((box,lemmaPf), jump, heat') =>
        trace[lcash.search] "conflict core {box.rs.size}; backtrack to {jump}"
        s := stack[jump]!
        stack := stack.take jump
        pushBox box
        ls := lemmaPf :: ls
        heat := heat'
    | .ok _ =>
      let cut ← choice (← get) t heat
      if cut.isNone || t.level >= depth || choices >= limit then
        trace[lcash] "paused ({choices} splits, model {cut.isNone})"
        return .ok (⟨stack[0]?.getD t, heat, ls⟩, ⟨t, cut.isSome⟩)
      let (i,d) := cut.get!
      trace[lcash.search] "decision {choices} var {i} := {d}"
      choices := choices+1
      stack := stack.push t
      s ← narrow (← get) {t with level := t.level+1} i d default
  throwError "internal error"
