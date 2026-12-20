module

public import OAI.NumberTheory.RankCircuits.Tally.Core

/-!
# Local normalization of a summand

The default atomizer distributes products inside a sum into scalar linear
combinations of monomials; it doesn't aim at ring-normalization inside or
outside sums. This file implements just the polynomial expansion, producing
a rewrite over a fresh index variable (later closed up in `Atom`).
-/

public section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

namespace Rule

-- Product expansion rewrites as specialized to our common Field interface.
variable {K : Type*} [Field K]

theorem addL (x y z : K) : (x + y) * z = x * z + y * z := add_mul x y z
theorem addR (x y z : K) : z * (x + y) = z * x + z * y := mul_add z x y
theorem subL (x y z : K) : (x - y) * z = x * z - y * z := sub_mul x y z
theorem subR (x y z : K) : z * (x - y) = z * x - z * y := mul_sub z x y
theorem negL (x z : K) : (-x) * z = -(x * z) := neg_mul x z
theorem negR (x z : K) : z * (-x) = -(z * x) := mul_neg z x

theorem leftL (c x z : K) : (c * x) * z = c * (x * z) := mul_assoc c x z
theorem leftR (c x z : K) : z * (c * x) = c * (z * x) := mul_left_comm z c x
theorem rightL (c x z : K) : (x * c) * z = (x * z) * c := mul_right_comm x c z
theorem rightR (c x z : K) : z * (x * c) = (z * x) * c := (mul_assoc z x c).symm
theorem divL (c x z : K) : (x / c) * z = (x * z) / c := by
  simpa only [div_eq_mul_inv] using rightL c⁻¹ x z
theorem divR (c x z : K) : z * (x / c) = (z * x) / c := by
  simpa only [div_eq_mul_inv] using rightR c⁻¹ x z

theorem comm (x y : K) : x * y = y * x := mul_comm x y
theorem inverse (x y : K) : x / y = x * y⁻¹ := div_eq_mul_inv x y
theorem square (x : K) : x ^ 2 = x * x := pow_two x

end Rule

meta section
open Lean Meta

/-! ## Combining rewrites -/

def Scalars.trans (s : Scalars) (a b : Rewrite) : Rewrite :=
  ⟨a.start, b.stop,
    match a.pf?, b.pf? with
    | none, v | v, none => v
    | some h, some h' =>
      some (mkAppN (mkConst ``Eq.trans [s.u.succ]) #[s.K,a.start,a.stop,b.stop,h,h'])⟩

def Scalars.unary (s : Scalars) (f : Expr) (a : Rewrite) : Rewrite :=
  ⟨mkApp f a.start, mkApp f a.stop,
    a.pf?.map fun h =>
      mkAppN (mkConst ``congrArg [s.u.succ,s.u.succ]) #[s.K,s.K,a.start,a.stop,f,h]⟩

/-- Also for binary relations: `D` at sort level `v`. -/
def Scalars.map₂ (s : Scalars) (D : Expr) (v : Level) (f : Expr) (a b : Rewrite) :
    Rewrite :=
  ⟨mkApp2 f a.start b.start, mkApp2 f a.stop b.stop,
    if a.pf?.isNone && b.pf?.isNone then none
    else some <|
      mkAppN (mkConst ``congrArg₂ [s.u.succ,s.u.succ,v])
        #[s.K,s.K,D,f,a.start,a.stop,b.start,b.stop,a.proof s,b.proof s]⟩

def Scalars.binary (s : Scalars) (f : Expr) (a b : Rewrite) : Rewrite :=
  s.map₂ s.K s.u.succ f a b

/-- Prepend to a rewrite one of the rules instantiated from `Rule`. -/
def Scalars.after (s : Scalars) (e : Expr) (rule : Name) (args : Array Expr) (a : Rewrite) :
    Rewrite :=
  let pf := mkAppN (mkApp2 (mkConst rule [s.u]) s.K s.inst) args
  s.trans ⟨e,a.start,some pf⟩ a

/-! ## Factor order -/

/-- View a node for our simple sorting heuristic. -/
structure Label where
  tag : UInt8
  k : Nat := 0
  n : Name := .anonymous
  children : Array Expr := #[]

/-- Application: emphasize head, then later arguments first (typically has
the effect of emphasizing the comparison of visible data).
As in Lean's `acLt`, use local-context order on free variables for stability.
We don't need a simplification order, aiming just to be consistent for
the same syntax.
-/
def label (e : Expr) : MetaM Label := do
  let e := e.consumeMData
  let z : Label := { tag := e.ctorWeight }
  match e with
  | .app .. =>
    return e.withAppRev fun f args =>
      { z with k := args.size, children := #[f] ++ args }
  | .const n _ => return { z with n }
  | .fvar x => return { z with k := (← x.getDecl).index }
  | .bvar k => return { z with k }
  | .proj n k v => return { z with n, k, children := #[v] }
  | .lam _ d b _ | .forallE _ d b _ => return { z with children := #[b,d] }
  | .letE _ d v b _ => return { z with children := #[b,v,d] }
  | .lit (.natVal k) => return { z with k }
  | .lit (.strVal s) => return { z with n := Name.mkSimple s }
  | _ => return z

partial def order (a b : Expr) : M Ordering := do
  if a == b then return .eq
  memo State.compare (fun st v => { st with compare := v }) (a,b) do
    let x ← label a
    let y ← label b
    if x.tag != y.tag then return compare x.tag y.tag
    if x.k != y.k then return compare x.k y.k
    if x.n != y.n then return Name.cmp x.n y.n
    for c in x.children, d in y.children do
      let cmp ← order c d
      if cmp != .eq then return cmp
    return .eq

/-! ## Recognizing a linear step -/

inductive Scale
  | left (c : Expr)
  | right (c : Expr)
  | div (c : Expr)
  | neg

inductive Form
  | const
  | scalar (op : Scale) (x : Expr)
  | plus (sub : Bool) (x y : Expr)
  /-- Both factors depend on the index. -/
  | product (x y : Expr)
  | atom

/-- Index variable is the current (most recent) engine-introduced fvar. -/
def index : M FVarId := do
  let some i := (← read).key | throwError "missing tally index"
  return i

def form (e : Expr) : M Form := do
  let i ← index
  if !e.containsFVar i then return .const
  match ← arith e with
  | .neg x => return .scalar .neg x
  | .bin .add x y => return .plus false x y
  | .bin .sub x y => return .plus true x y
  | .bin .mul x y =>
    if !x.containsFVar i then return .scalar (.left x) y
    if !y.containsFVar i then return .scalar (.right y) x
    return .product x y
  | .bin .div x y =>
    if !y.containsFVar i then return .scalar (.div y) x
    return .atom
  | _ => return .atom

/-! ## Multiplying normalized expressions

Normal forms are built from
* constants (not further normalized),
* dependent atoms, and monomials, i.e. right-associated products thereof
  (sorted if enabled),
* addition and subtraction, negation, multiplication or division by a
  constant.

Constants, atoms and so on are determined syntactically per index binder.
-/

/-- Pull out a scalar through a product. Suppose `e` is
`(op x) * z` (`left` true) or `z * (op x)` (`left` false). Given
a rewrite of `x * z` (resp. `z * x`), compose the rewrite.
-/
def Scale.step (s : Scalars) (e : Expr) (left : Bool) (op : Scale) (x z : Expr)
    (a : Rewrite) : Rewrite :=
  match op with
  | .left c =>
    s.after e (if left then ``Rule.leftL else ``Rule.leftR) #[c,x,z]
      (s.binary s.mul (.rfl c) a)
  | .right c =>
    s.after e (if left then ``Rule.rightL else ``Rule.rightR) #[c,x,z]
      (s.binary s.mul a (.rfl c))
  | .div c =>
    s.after e (if left then ``Rule.divL else ``Rule.divR) #[c,x,z]
      (s.binary s.div a (.rfl c))
  | .neg =>
    s.after e (if left then ``Rule.negL else ``Rule.negR) #[x,z]
      (s.unary s.neg a)

def Scalars.distribute (s : Scalars) (e : Expr) (left sub : Bool) (x y z : Expr)
    (a b : Rewrite) : Rewrite :=
  if sub then
    s.after e (if left then ``Rule.subL else ``Rule.subR) #[x,y,z]
      (s.binary s.sub a b)
  else
    s.after e (if left then ``Rule.addL else ``Rule.addR) #[x,y,z]
      (s.binary s.add a b)

def Form.first : Form → Expr → Expr
  | .product x _, _ => x
  | _, x => x

partial def product (x y : Expr) : M Rewrite :=
  memo State.product (fun st v => { st with product := v }) (x,y) do
    let s ← scalars
    let e := mkApp2 s.mul x y
    let fx ← form x
    let fy ← form y
    match fx,fy with
    | .const,_ | _,.const => return .rfl e
    | .scalar op a, _ => return op.step s e true a y (← product a y)
    | _, .scalar op b => return op.step s e false b x (← product x b)
    | .plus sub a b, _ =>
      return s.distribute e true sub a b y (← product a y) (← product b y)
    | _, .plus sub a b =>
      return s.distribute e false sub a b x (← product x a) (← product x b)
    | _,_ =>
      -- Both monomials. Merge.
      let cmp ← if (← cfg).sort then order (fy.first y) (fx.first x) else pure .eq
      if cmp == .lt then
        if let .product a b := fy then
          return (Scale.left a).step s e false b x (← product x b)
        return s.after e ``Rule.comm #[x,y] (.rfl (mkApp2 s.mul y x))
      else
        if let .product a b := fx then
          return (Scale.left a).step s e true b y (← product b y)
        return .rfl e

/-! ## Summand expansion -/

def productStep (a b : Rewrite) : M Rewrite := do
  let s ← scalars
  return s.trans (s.binary s.mul a b) (← product a.stop b.stop)

/-- Expansion for index variable. -/
partial def normalize (e : Expr) : M Rewrite :=
  memo State.norm (fun st v => { st with norm := v }) e do
    let s ← scalars
    let i ← index
    let e ← head e
    if !e.containsFVar i then return .rfl e
    match ← arith e with
    | .bin .mul x y => productStep (← normalize x) (← normalize y)
    | .bin .div x y =>
      let a ← normalize x
      let y ← head y
      if !y.containsFVar i then return s.binary s.div a (.rfl y)
      return s.after e ``Rule.inverse #[x,y]
        (← productStep a (.rfl (mkApp s.inv y)))
    | .bin k x y => return s.binary (s.bin k) (← normalize x) (← normalize y)
    | .neg x => return s.unary s.neg (← normalize x)
    | .square x =>
      let a ← normalize x
      return s.after e ``Rule.square #[x] (← productStep a a)
    | .other => return .rfl e

end
end OAI.NumberTheory.RankCircuits.Tally.Engine
