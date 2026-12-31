module
public import OAI.Tactic.SIMD.Col.Rank
public meta import Lean.Expr

/-!
# Equational proof IR: stable scalar syntax

Pointwise versions of `SIMD.Col` operations. The meta interface lets
clients emit the *same syntax*, so definitional equality needn't
compare shared sub-DAGs via any unfolding. All natural parameters in
the emitted scalar terms are raw Nat literals (except symbolic table
size in schemas); bit-vector literals are normalized (value below
`2^width`).
-/

@[expose] public section
namespace OAI.Tactic.RelationalAlgebra
open SIMD

namespace Op

def row (w k n : Nat) (f : Col w) (i : BitVec k) : BitVec w :=
  Col.get n f i.toNat

def rank (w k n : Nat) (f : Col w) (x : BitVec w) : BitVec k :=
  Col.rank k n f x

def lit (w c : Nat) : BitVec w :=
  BitVec.ofNat w c

def app (w k : Nat) (x : BitVec w) (y : BitVec k) : BitVec (w+k) :=
  x ++ y

def extract (w start len : Nat) (x : BitVec w) : BitVec len :=
  x.extractLsb' start len

def mux (w : Nat) (x : BitVec 1) (y : BitVec w) (z : BitVec w) : BitVec w :=
  cond x[0] y z

def not (w : Nat) (x : BitVec w) : BitVec w :=
  ~~~x

def and (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec w :=
  x &&& y

def or (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec w :=
  x ||| y

def xor (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec w :=
  x ^^^ y

def add (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec w :=
  x + y

def sub (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec w :=
  x - y

def mul (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec w :=
  x * y

def udiv (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec w :=
  x / y

def umod (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec w :=
  x % y

def eq (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec 1 :=
  BitVec.ofBool (x == y)

def ult (w : Nat) (x : BitVec w) (y : BitVec w) : BitVec 1 :=
  BitVec.ofBool (BitVec.ult x y)

def shl (w k : Nat) (x : BitVec w) (y : BitVec k) : BitVec w :=
  x <<< y.toNat

def lshr (w k : Nat) (x : BitVec w) (y : BitVec k) : BitVec w :=
  x >>> y.toNat

end Op

meta section
open Lean

/-- The operator labeling a node of the scalar DAG.
`row` and `rank` take a table **id** here. Parameters `w k` match those
of the `Op` functions (in particular `rank w k` returns width `k`). -/
inductive Tag where
  | var (w idx : Nat)
  | lit (w c : Nat)
  | row (w k table : Nat)
  | rank (w k table : Nat)
  | app (w k : Nat)
  | extract (w start len : Nat)
  | mux (w : Nat)
  | not (w : Nat)
  | and (w : Nat)
  | or (w : Nat)
  | xor (w : Nat)
  | eq (w : Nat)
  | ult (w : Nat)
  | add (w : Nat)
  | sub (w : Nat)
  | mul (w : Nat)
  | udiv (w : Nat)
  | umod (w : Nat)
  | shl (w k : Nat)
  | lshr (w k : Nat)
deriving Inhabited, BEq, Hashable, Repr

structure Node where
  tag : Tag
  args : Array Nat := #[]
deriving Inhabited, BEq, Hashable, Repr

/-- Information to emit a scalar table reference. -/
structure ColRef where
  size : Expr
  col : Expr
deriving Inhabited

abbrev Vars := Nat → Nat → Expr
abbrev Cols := Nat → ColRef

def Tag.head (vars : Vars) (cols : Cols) (tag : Tag) : Expr :=
  let n := mkRawNatLit
  match tag with
  | .var w i => vars w i
  | .lit w c => mkApp2 (mkConst ``Op.lit) (n w) (n c)
  | .row w k t => mkApp4 (mkConst ``Op.row) (n w) (n k) (cols t).size (cols t).col
  | .rank w k t => mkApp4 (mkConst ``Op.rank) (n w) (n k) (cols t).size (cols t).col
  | .app w k => mkApp2 (mkConst ``Op.app) (n w) (n k)
  | .extract w start len => mkApp3 (mkConst ``Op.extract) (n w) (n start) (n len)
  | .mux w => mkApp (mkConst ``Op.mux) (n w)
  | .not w => mkApp (mkConst ``Op.not) (n w)
  | .and w => mkApp (mkConst ``Op.and) (n w)
  | .or w => mkApp (mkConst ``Op.or) (n w)
  | .xor w => mkApp (mkConst ``Op.xor) (n w)
  | .eq w => mkApp (mkConst ``Op.eq) (n w)
  | .ult w => mkApp (mkConst ``Op.ult) (n w)
  | .add w => mkApp (mkConst ``Op.add) (n w)
  | .sub w => mkApp (mkConst ``Op.sub) (n w)
  | .mul w => mkApp (mkConst ``Op.mul) (n w)
  | .udiv w => mkApp (mkConst ``Op.udiv) (n w)
  | .umod w => mkApp (mkConst ``Op.umod) (n w)
  | .shl w k => mkApp2 (mkConst ``Op.shl) (n w) (n k)
  | .lshr w k => mkApp2 (mkConst ``Op.lshr) (n w) (n k)

def Tag.emit (vars : Vars) (cols : Cols) (tag : Tag) (args : Array Expr) : Expr :=
  mkAppN (tag.head vars cols) args

def Node.emit (vars : Vars) (cols : Cols) (get : Nat → Expr) (node : Node) : Expr :=
  node.tag.emit vars cols (node.args.map get)

def Tag.width : Tag → Nat
  | .app w k => w + k
  | .extract _ _ len => len
  | .rank _ k _ => k
  | .eq _ | .ult _ => 1
  | .var w _ | .lit w _ | .row w _ _ | .mux w | .not w | .and w | .or w | .xor w
  | .add w | .sub w | .mul w | .udiv w | .umod w | .shl w _ | .lshr w _ => w

def mkBV (w : Nat) : Expr := mkApp (mkConst ``BitVec) (mkRawNatLit w)
def mkLit (w v : Nat) : Expr :=
  mkApp2 (mkConst ``Op.lit) (mkRawNatLit w) (mkRawNatLit v)
def mkBEqType (w : Nat) (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.one]) (mkBV w) a b
/-- Truth proposition used for hypotheses/conclusions of exported theorems. -/
def mkHolds (e : Expr) : Expr := mkBEqType 1 e (mkLit 1 1)

end
end OAI.Tactic.RelationalAlgebra
