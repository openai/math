module
public import OAI.NumberTheory.RankCircuits.NSA.LegalTactic

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA.RichMeta
open Lean Meta Elab

initialize registerTraceClass `NSA.rich
initialize registerTraceClass `NSA.rich.match
initialize registerTraceClass `NSA.rich.search

/-- Predicate roles; by default "ordinary" (side condition). -/
inductive Kind where
  /-- P f where f : (i : I) → … -/
  | family
  /-- Always δ-reduce, e.g. RewardOn. -/
  | reduce
  deriving BEq, Inhabited

/-- Rigid or wildcard head. -/
inductive Head where
 | symbol (fn : Name)
 | var (id : FVarId)
 | idx  -- identity
 | forallE
 | lambda
 | any
 deriving BEq, Hashable, Inhabited

export LegalMeta (betaHead)

def key (e : Expr) (index := false) : Head :=
 match e.getAppFn with
 | .const n _ => .symbol n
 | .fvar id => .var id
 | .bvar 0 => if index then .idx else .any
 | .lam .. => .lambda
 | .forallE .. => .forallE
 | _ => .any

/-- Cheap lookup key for family and side rules. For family rules, also
record a flag for a point expression syntactically free of the index;
skip it for patterns showing index dependence. -/
structure Pattern where
  pred : Name
  point : Head
  /-- For `familyPattern`, spelling has no bvar occurrence of index. -/
  constant : Bool := false
  deriving Inhabited

/-- Candidate index. -/
abbrev Rules (α : Type) := PersistentHashMap (Name × Head) (List (Pattern × Nat × α))

variable {α : Type}

def Rules.add (s : Rules α) (p : Pattern) (priority : Nat) (a : α) : Rules α :=
  let k := (p.pred,p.point)
  s.insert k ((p,priority,a) :: (s.find? k).getD [])

def Rules.find (s : Rules α) (p : Pattern) : List (Pattern × Nat × α) :=
  let exact := (s.find? (p.pred,p.point)).getD []
  let all := if p.point == .any then exact
    else exact ++ (s.find? (p.pred,.any)).getD []
  if p.constant then all else all.filter (!·.1.constant)

/-- Attribute tables, shared through a scoped environment extension. -/
structure Database where
  predKind : NameMap Kind := {}
  /-- User-tagged for δ at family heads. -/
  unfold : NameSet := {}
  family : Rules Name := {}
  pull : NameMap (Name × Nat) := {}
  legal : NameMap Name := {}
  /-- Side condition rules. Index by last argument (if any). -/
  side : Rules Name := {}
  deriving Inhabited

inductive Entry where
 | pred (p : Name) (k : Kind)
 | unfold (f : Name)
 | rule (p : Pattern) (n : Name) (prio : Nat)
 | side (p : Pattern) (n : Name) (prio : Nat)
 | pull (p n : Name) (premise : Nat)
 | legal (p n : Name)
 deriving Inhabited

initialize ext : SimpleScopedEnvExtension Entry Database ← registerSimpleScopedEnvExtension {
 initial := {}
 addEntry := fun s e => match e with
   | .pred p k => { s with predKind := s.predKind.insert p k }
   | .unfold f => { s with unfold := s.unfold.insert f }
   | .rule p n r => { s with family := s.family.add p r n }
   | .side p n r => { s with side := s.side.add p r n }
   | .pull p n i => { s with pull := s.pull.insert p (n,i) }
   | .legal p n => { s with legal := s.legal.insert p n }
}

def familyPattern (pred : Name) (point : Expr) : Pattern :=
  ⟨pred,key point true,!(point.hasLooseBVar 0)⟩

def sidePattern (pred : Name) (type : Expr) : MetaM Pattern := do
  let k ← if let .app _ x := type then do pure <| key (← betaHead x)
    else pure .any
  return { pred, point := k }

/-- δ-reduce on predicate head wrappers. Also works on open terms. -/
partial def predHead (db : Database) (e : Expr) : MetaM Expr := withIncRecDepth do
  let t ← betaHead e
  if t.isAppOfArity ``autoParam 2 || t.isAppOfArity ``optParam 2
      || t.isAppOfArity ``outParam 1 || t.isAppOfArity ``semiOutParam 1 then
    return ← predHead db (t.getArg! 0)
  if let some n := t.getAppFn.constName? then
    if db.predKind.find? n == some .reduce then
      let some f ← delta? t | throwError "failed to reduce rich predicate {n}"
      return ← predHead db f
  return t

structure Conclusion where
  num : Nat
  type : Expr
  family : Bool
  pat : Pattern
  deriving Inhabited

partial def body (db : Database) (e : Expr) (n := 0) : MetaM (Nat × Expr) :=
 withIncRecDepth do
  let t ← predHead db e
  if t.isForall then body db t.bindingBody! (n+1) else return (n,t)

/-- Analyze a rule: strip binders; index by conclusion. For family
rules (predicate classified via `rich_pred`), apply the family argument
to a fresh index; βζ at head. Note: the goal-directed search normalizes
some projections too (`family?`), but here we rely on syntax. -/
def parse? (db : Database) (type : Expr) : MetaM (Option Conclusion) := do
  let (num,t) ← body db type
  let some p := t.getAppFn.constName? | return none
  if db.predKind.find? p == some .family then
    let .app _ x := t | return none
    let b ← betaHead (mkApp (x.liftLooseBVars 0 1) (.bvar 0))
    return some ⟨num,t,true,familyPattern p b⟩
  return some ⟨num,t,false,← sidePattern p t⟩

def registerAttr (attrName : Name) (descr : String)
    (k : Name → Syntax → Database → MetaM Entry) : IO Unit :=
  registerBuiltinAttribute {
    name := attrName
    descr
    add := fun n stx kind => do
      ensureAttrDeclIsPublic attrName n kind
      ext.add (← (k n stx (ext.getState (← getEnv))).run') kind
  }

initialize
  registerAttr `rich_pred
    "rich tactic: predicate on families (family argument last)"
    fun n _ _ => return .pred n .family
initialize
  registerAttr `rich_reduce
    "rich tactic: always δ-reduce predicate"
    fun n _ _ => return .pred n .reduce
initialize
  registerAttr `rich_unfold
    "rich tactic: also try unfolding at body of family"
    fun n _ _ => return .unfold n

initialize
  registerAttr `rich
    "rich tactic: rule concluding a family predicate"
    fun n stx db => do
      let some c ← parse? db (← getConstInfo n).type
        | throwError "not a rich rule"
      unless c.family do throwError "not a rich family predicate: {c.pat.pred}"
      return .rule c.pat n (← Attribute.Builtin.getPrio stx)

initialize
  registerAttr `rich_side
    "rich tactic: rule solving side conditions"
    fun n stx db => do
      let some c ← parse? db (← getConstInfo n).type
        | throwError "not a side rule"
      if c.family then throwError "rich family predicate: {c.pat.pred}"
      return .side c.pat n (← Attribute.Builtin.getPrio stx)

initialize
  registerAttr `rich_pull
    "rich tactic: lemma for reindexing a local fact, first premise of that family predicate"
    fun n _ db => do
      let type := (← getConstInfo n).type
      let some c ← parse? db type
        | throwError "not a pull rule"
      unless c.family do throwError "not a rich family predicate: {c.pat.pred}"
      let mut t := type
      for i in [:c.num] do
        t ← predHead db t
        if (← predHead db t.bindingDomain!).getAppFn.constName? == some c.pat.pred then
          return .pull c.pat.pred n i
        t := t.bindingBody!
      throwError "missing source premise for {c.pat.pred}"

initialize
  registerAttr `rich_legal
    "rich tactic: last binder proves family predicate; yields Legal"
    fun n _ db => do
      let type := (← getConstInfo n).type
      let mut t := type
      let mut p := none
      for _ in [:(← body db type).1] do
        t ← predHead db t
        p := some t.bindingDomain!
        t := t.bindingBody!
      let some p₀ := p | throwError "missing premise"
      if let some pred := (← predHead db p₀).getAppFn.constName? then
        if db.predKind.find? pred == some .family then
          return .legal pred n
      throwError "missing family predicate premise"
