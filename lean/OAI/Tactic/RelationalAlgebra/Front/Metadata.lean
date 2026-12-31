module
public meta import Lean.Compiler.NoncomputableAttr

public import OAI.Tactic.RelationalAlgebra.Front.Bridge
public import OAI.Tactic.SIMD.Auxiliary
public meta import Lean.Elab.Command

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Metadata of reified terms, obligations and challenge rules

The problem exporter reads this metadata with `getMetadata` and serializes it
with `Metadata.export`.
-/

meta section
open Lean Meta

def checked (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasMVar then throwError "unresolved metavariables: {e}"
  return e

def closed (e : Expr) : MetaM Expr := do
  let e ← checked e
  if e.hasFVar || e.hasLevelParam then throwError "expression must be closed: {e}"
  return e

-- Very large raw literals need not fit .olean compact regions.
-- Guard against accidentally persisting an intermediate reduction
-- result (lookup packed data itself uses chunks; see SIMD.Auxiliary).
private def checkLiteralSize (e : Expr) : MetaM Unit := do
  let oversized : Expr → Bool := fun
    | .lit (.natVal n) => n.log2 >= 480 * 1024
    | _ => false
  if (e.find? oversized).isSome then
    throwError "oversized literal in RelationalAlgebra frontend declaration"

def declare (name : Name) (isThm : Bool) (type value : Expr) : MetaM Unit := do
  let (type,value) := ShareCommon.shareCommon' (← closed type, ← closed value)
  checkLiteralSize type
  checkLiteralSize value
  if isThm then
    addDecl (.thmDecl { name, levelParams := [], type, value })
  else
    addDecl (.defnDecl {
      name, levelParams := [], type, value
      hints := .regular (getMaxHeight (← getEnv) value + 1)
      safety := .safe
    })
    modifyEnv (addNoncomputable · name)

-- Names simple enough for exchange as one dotted token (no escaping).
def asText (n : Name) : String := n.toString (escape := false)

partial def checkName : Name → MetaM Unit
  | .str p s => do
    if !p.isAnonymous then checkName p
    if s.isEmpty || s.any (fun c => c.isWhitespace || c == '.' || c == '\x0c') then
      throwError "bad name '{s}'"
  | n => throwError "expected simple dotted name: {n}"

structure ParamInfo where
  name : Name
  w : Nat
  table : Bool

structure Metadata where
  ns : Name
  /-- Canonical columns (definition bodies `lane n w x`). -/
  inputs : Array Name := #[]
  params : Array ParamInfo := #[]
  defines : Array Name := #[]
  predicates : Array Name := #[]
  rules : Array Name := #[]
  forwards : Array Name := #[]
  /-- Name and variable count each. -/
  obligations : Array (Name × Nat) := #[]
  scalars : Array Name := #[]
  code : Array String := #[]

initialize ext : SimplePersistentEnvExtension Metadata (NameMap Metadata) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m a => m.insert a.ns a
    addImportedFn := fun as => as.foldl (fun m xs =>
      xs.foldl (fun m a => m.insert a.ns a) m) {}
  }

def getMetadata (ns : Name) : MetaM Metadata := do
  if let some data := (ext.getState (← getEnv)).find? ns then return data
  throwError "unknown ra schema {ns} (use fully qualified name)"

def raw (e : Expr) : MetaM Nat := do
  let .lit (.natVal k) := e | throwError "expected raw Nat literal"
  return k

partial def hex (n : Nat) : String :=
  go n (n.log2 / 4 + 1)
where
 go (n len : Nat) : String :=
  if len ≤ 256 then
    -- prefix digit to fix length
    String.ofList (Nat.toDigits 16 (n + (1 <<< (4 * len)))).tail
  else
    let k := len / 2
    go (n >>> (4*k)) (len-k) ++ go (n &&& ((1 <<< (4*k)) - 1)) k

def Metadata.export (d : Metadata) : MetaM String := do
  let mut s := s!"ra_front {asText d.ns}\n"
  for i in d.inputs do
    let e := (← getConstInfo i).value!
    unless e.isAppOfArity ``lane 3 do throwError "expected partial lane app"
    let #[n,w,x] := e.getAppArgs | unreachable!
    let n ← raw n
    let w ← raw w
    let some x := bigNat? x | throwError "expected packed literal"
    s := s ++ s!"input {n} {w} {hex x}\n"
  for p in d.params do
    s := s ++ s!"{if p.table then "table" else "scalar"} {asText p.name} {p.w}\n"
  s := s ++ "code\n"
  for line in d.code do
    s := s ++ line ++ "\n"
  return s ++ "end\n"

structure EmitState where
  metadata : Metadata
  inputData : Std.HashMap (Nat × Nat × Nat) Name := {}
  inputIdx : NameMap Nat := {}
  terms : Std.HashMap String Nat := {}

structure Emitter where
  state : IO.Ref EmitState

def Emitter.new (ns : Name) : MetaM Emitter := do
  return ⟨← IO.mkRef { metadata := { ns } }⟩

def Emitter.finish (out : Emitter) : MetaM Unit := do
  let d := (← out.state.get).metadata
  modifyEnv (ext.addEntry · d)

def Emitter.modify (out : Emitter) (f : Metadata → Metadata) : MetaM Unit :=
  out.state.modify (fun s => { s with metadata := f s.metadata })

def Emitter.write (out : Emitter) (line : String) : MetaM Unit :=
  out.modify fun m => { m with code := m.code.push line }

def Emitter.input (out : Emitter) (n w x : Nat) : MetaM Expr := do
  if let some name := (← out.state.get).inputData[(n,w,x)]? then return mkConst name
  if x >>> (n*w) != 0 then throwError "high packed bits in LUT must be zero"
  let id := (← out.state.get).metadata.inputs.size
  let name := ((← out.state.get).metadata.ns ++ `input).str s!"lut{id}"
  let t := mkApp (mkConst ``Col) (mkRawNatLit w)
  declare name false t
    (mkApp3 (mkConst ``lane) (mkRawNatLit n) (mkRawNatLit w) (mkBigNat x))
  out.modify fun m => {m with inputs := m.inputs.push name}
  out.state.modify fun s => {s with
    inputData := s.inputData.insert (n,w,x) name
    inputIdx := s.inputIdx.insert name id}
  return mkConst name

def Emitter.term (out : Emitter) (line : String) : MetaM String := do
  if let some id := (← out.state.get).terms[line]? then return toString id
  let id := (← out.state.get).terms.size
  out.write ("tm " ++ line)
  out.state.modify fun s => { s with terms := s.terms.insert line id }
  return toString id

/-- Serialize a scalar DAG in a fixed variable context. -/
partial def Emitter.mkSerializer (out : Emitter) (params : Std.HashMap Expr Name)
    (vars : Array Expr) : MetaM (Expr → MetaM String) := do
  return go (← IO.mkRef {})
 where
  go (cache : IO.Ref (Std.HashMap Expr String)) (e : Expr) : MetaM String := withIncRecDepth do
    if let some id := (← cache.get)[e]? then return id
    let f := go cache
    let line ← match_expr e with
    | Op.lit w c => pure s!"lit {← raw w} {hex (← raw c)}"
    | Op.row _ _ _ col i =>
      if let some name := params[col]? then pure s!"row {asText name} {← f i}"
      else if let some n := col.constName?.bind ((← out.state.get).inputIdx.find? ·) then
        pure s!"lookup {n} {← f i}"
      else throwError "unknown column {col}"
    | Op.extract _ s l x => pure s!"extract {← raw s} {← raw l} {← f x}"
    | Op.mux _ c x y => pure s!"mux {← f c} {← f x} {← f y}"
    | Op.not _ x => pure s!"not {← f x}"
    | Op.app _ _ x y => pure s!"app {← f x} {← f y}"
    | Op.and _ x y => pure s!"and {← f x} {← f y}"
    | Op.or _ x y => pure s!"or {← f x} {← f y}"
    | Op.xor _ x y => pure s!"xor {← f x} {← f y}"
    | Op.eq _ x y => pure s!"eq {← f x} {← f y}"
    | Op.ult _ x y => pure s!"ult {← f x} {← f y}"
    | Op.add _ x y => pure s!"add {← f x} {← f y}"
    | Op.sub _ x y => pure s!"sub {← f x} {← f y}"
    | Op.mul _ x y => pure s!"mul {← f x} {← f y}"
    | Op.udiv _ x y => pure s!"udiv {← f x} {← f y}"
    | Op.umod _ x y => pure s!"umod {← f x} {← f y}"
    | Op.shl _ _ x y => pure s!"shl {← f x} {← f y}"
    | Op.lshr _ _ x y => pure s!"lshr {← f x} {← f y}"
    | _ =>
      if let some i := vars.idxOf? e then
        let w ← raw (← inferType e).appArg!
        pure s!"var {w} {i}"
      else if let some name := params[e]? then pure s!"param {asText name}"
      else throwError "unknown scalar {e}"
    let id ← out.term line
    cache.modify (·.insert e id)
    return id
