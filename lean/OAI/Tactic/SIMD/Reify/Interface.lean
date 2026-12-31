module
public import OAI.Tactic.SIMD.Basic
public import OAI.Tactic.SIMD.Term
public import Lean.Meta.Basic
public meta import Lean.Meta.AppBuilder
public meta import Lean.Meta.LitValues

/-! Meta API for reifying finite operations into `Tm`. -/

public meta section
namespace OAI.Tactic.SIMD.Reify

open Lean Meta

structure Bits where
  w : Nat
  tm : Expr
deriving Inhabited

inductive Kind where
  | prop
  | nat
  | data (type codec : Expr)
deriving Inhabited

/-- A reified scalar expression `e`. In semantics `s`, `tm` has type
`Tm s.Var s.Lut w`. The proof establishes, writing `v := tm.eval s.vars s.luts`:
* `.prop`: width 1, `v = 1 ↔ e`
* `.nat`: `v.toNat = e`
* `.data _ _`: `v = Codec.encode e`, width of codec.

Widths must be closed. `tm` is normally a DAG of explicit constructors. -/
structure Result extends Bits where
  kind : Kind
  proof : Expr
deriving Inhabited

structure Semantics where
  Var : Expr
  Lut : Expr
  vars : Expr
  luts : Expr

/-- Main callback type. Caches between calls; keep local/metavariable context stable. -/
abbrev Reifier := Expr → MetaM Result

structure Context extends Semantics where
  /-- First chance to handle a construct (usually free variables). -/
  custom? : Reifier → Expr → MetaM (Option Result) := fun _ _ => pure none
  /-- Called at `table.row i` with the term for `i`. Return a lookup label such that
  `luts label` is defeq to `fun i => Codec.encode (table.row i)`. -/
  mkLookup : (table : Expr) → (idx : Bits) → MetaM Expr :=
    fun _ _ => throwError "table lookup not supported in this context"

def Semantics.args (s : Semantics) : Array Expr := #[s.Var, s.Lut, s.vars, s.luts]

def Semantics.mkEval (s : Semantics) (x : Bits) : Expr :=
  mkAppN (mkConst ``Tm.eval) (s.args ++ #[mkRawNatLit x.w, x.tm])

partial def readNat (e : Expr) : MetaM Nat := do
  let v ← withTransparency .all (whnf e)
  if let some k := getRawNatValue? v then return k
  else if v.isConstOf ``Nat.zero then return 0
  else if v.isAppOfArity ``Nat.succ 1 then return (← readNat v.appArg!)+1
  else throwError "expected reducible Nat expression, got {e}"

def synthCodec (type : Expr) : MetaM (Expr × Nat) := do
  let c ← synthInstance (mkApp (mkConst ``Codec) type)
  return (c, ← readNat (mkApp2 (mkConst ``Codec.width) type c))

/-- Reify data expression `e` as variable. Assumes `s.vars label` defeq `Codec.encode e`. -/
def mkDefEqVar (s : Semantics) (e label : Expr) : MetaM Result := do
  let ty ← inferType e
  let (c,w) ← synthCodec ty
  let tm := mkApp4 (mkConst ``Tm.var) s.Var s.Lut (mkRawNatLit w) label
  return { w, tm, kind := .data ty c,
           proof := ← mkEqRefl (s.mkEval ⟨w, tm⟩) }

/-- Constructor view, preserving DAG children as `Bits`. -/
inductive Node where
  | var (v : Expr)
  | lookup (lut : Expr) (i : Bits)
  | lit (k : Nat)
  | app (x : Bits) (y : Bits)
  | extract (start len : Nat) (x : Bits)
  | mux (c : Bits) (x : Bits) (y : Bits)
  | not (x : Bits)
  | and (x : Bits) (y : Bits)
  | or (x : Bits) (y : Bits)
  | xor (x : Bits) (y : Bits)
  | eq (x : Bits) (y : Bits)
  | ult (x : Bits) (y : Bits)
  | add (x : Bits) (y : Bits)
  | sub (x : Bits) (y : Bits)
  | mul (x : Bits) (y : Bits)
  | udiv (x : Bits) (y : Bits)
  | umod (x : Bits) (y : Bits)
  | shl (x : Bits) (y : Bits)
  | lshr (x : Bits) (y : Bits)
deriving Inhabited

def Bits.node (b : Bits) : MetaM Node := do
  match_expr b.tm with
  | Tm.var _ _ _ v =>
    return .var v
  | Tm.lookup _ _ _ k lut i =>
    return .lookup lut ⟨← readNat k, i⟩
  | Tm.lit _ _ _ v => return .lit (← readNat v)
  | Tm.app _ _ w k x y =>
    return .app ⟨← readNat w, x⟩ ⟨← readNat k, y⟩
  | Tm.extract _ _ w s l x =>
    return .extract (← readNat s) (← readNat l) ⟨← readNat w, x⟩
  | Tm.mux _ _ w c x y =>
    return .mux ⟨1, c⟩ ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.not _ _ w x =>
    return .not ⟨← readNat w, x⟩
  | Tm.and _ _ w x y =>
    return .and ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.or _ _ w x y =>
    return .or ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.xor _ _ w x y =>
    return .xor ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.eq _ _ w x y =>
    return .eq ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.ult _ _ w x y =>
    return .ult ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.add _ _ w x y =>
    return .add ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.sub _ _ w x y =>
    return .sub ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.mul _ _ w x y =>
    return .mul ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.udiv _ _ w x y =>
    return .udiv ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.umod _ _ w x y =>
    return .umod ⟨← readNat w, x⟩ ⟨← readNat w, y⟩
  | Tm.shl _ _ w k x y =>
    return .shl ⟨← readNat w, x⟩ ⟨← readNat k, y⟩
  | Tm.lshr _ _ w k x y =>
    return .lshr ⟨← readNat w, x⟩ ⟨← readNat k, y⟩
  | _ => throwError "expected Tm constructor, got {b.tm}"

end OAI.Tactic.SIMD.Reify
