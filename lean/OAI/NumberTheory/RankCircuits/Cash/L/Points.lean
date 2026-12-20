module

public meta import OAI.NumberTheory.RankCircuits.Cash.L.Nums
public meta import OAI.NumberTheory.RankCircuits.Cash.L.Box

/-!
Log points, relations and construction of the point set. In particular,
for numeric constants use gcds to find an independent multiplicative basis
and take linear combinations on logs.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Lean Proof

structure Theory where
  law : Expr

def Theory.ap (t : Theory) (n : Name) (args : Array Expr := #[]) : Build Expr := do
  return mkAppN (← Cash.ap n #[t.law]) args

structure Point where
  x : Vec
  l : Vec
  /-- Link x l -/
  pf : Build Expr
deriving Inhabited

namespace Theory

variable (t : Theory)

def zero : Point := ⟨0, 0, t.ap ``linkZero⟩
def one : Point := ⟨1, 0, t.ap ``linkOne⟩

def neg (p : Point) : Point :=
  let y := -p.x
  ⟨y,p.l,do
    t.ap ``linkNeg #[← vl p.x, ← vl y, ← vl p.l, ← p.pf, ← addOk p.x y]⟩

def same (p q : Point) : Fact :=
  let d := p.l + -q.l
  ⟨⟨d,.eq⟩,{pf := do
    t.ap ``linkSame #[← vl p.x, ← vl p.l, ← vl q.l, ← vl d, ← p.pf, ← q.pf, ← addOk d q.l]}⟩

/-- r.x = p.x*q.x -/
def prod (p q r : Point) : Clause :=
  let s := p.l + q.l
  let d := r.l + -s
  ⟨⟨r.x,.eq⟩,⟨d,.eq⟩, do
    t.ap ``prodLinked #[← vl p.x, ← vl q.x, ← vl r.x, ← vl p.l, ← vl q.l,
      ← vl r.l, ← vl s, ← vl d, ← p.pf, ← q.pf, ← r.pf,
      ← mulOk p.x q.x, ← addOk p.l q.l, ← addOk d s]⟩

def square (p r : Point) : Fact :=
  let s := p.l + p.l
  let d := r.l + -s
  ⟨⟨d,.eq⟩,{pf := do
    t.ap ``sqLinked #[← vl p.x, ← vl r.x, ← vl p.l,
      ← vl r.l, ← vl s, ← vl d, ← p.pf, ← r.pf,
      ← mulOk p.x p.x, ← addOk p.l p.l, ← addOk d s]}⟩

def registerZero (p : Point) : Register Unit := do
  unless p.x.asConst?.isSome || p.l.isZero do
    let i ← intern p.x
    let j ← intern p.l
    pushBox <| nogood #[(i.id,4),(j.id,3)] fun es => do
      t.ap ``atZero #[← vl p.x, ← vl p.l, ← p.pf, ← (es[0]!.scale i.r).pf, ← (es[1]!.scale j.r).pf]

def tg (p : Point) : Vec := (p.x + -(1:Vec)) + -p.l

def registerTangent (p : Point) : Register Unit := do
  let d := p.x + -(1:Vec)
  let e := tg p
  if d.isZero || p.x.isZero then return
  let i ← intern p.x
  let j ← intern d
  let k ← intern e
  let args : Build (Array Expr) := do
    return #[← vl p.x, ← vl p.l, ← vl d, ← vl e, ← p.pf, ← addOk d 1, ← addOk e p.l]
  pushBox <| nogood #[(i.id,i.turn 1), (k.id,k.turn 2)] fun es => do
    t.ap ``tangentWeak ((← args) ++ #[← (es[0]!.scale i.r).pf, ← (es[1]!.scale k.r).pf])
  pushBox <| nogood #[(i.id,i.turn 1), (j.id,3), (k.id,k.turn 6)] fun es => do
    t.ap ``tangent ((← args) ++ #[← (es[0]!.scale i.r).pf, ← (es[1]!.scale j.r).pf, ← (es[2]!.scale k.r).pf])

def registerPair (p q : Point) : Register Unit := do
  let d := p.x + -q.x
  let e := p.l + -q.l
  let i ← intern p.x
  let j ← intern q.x
  let a ← intern d
  let b ← intern e
  pushBox ⟨#[i.stub OrderBox.xRow, j.stub OrderBox.yRow, a.stub OrderBox.dRow, b.stub OrderBox.eRow],
    2047, fun es => do
      let es := es.zipWith (fun z r => z.scale r.r) #[i,j,a,b]
      t.ap ``OrderBox.conflict (#[← vl p.x, ← vl p.l, ← vl q.x, ← vl q.l, ← vl d, ← vl e,
        ← p.pf, ← q.pf, ← addOk d q.x, ← addOk e q.l] ++
        es.map (fun z => mkRawNatLit z.d) ++ (← es.mapM (·.pf)) ++ #[rflTrue])⟩

/-! ### Numeric reconstruction -/

def pos (x : Vec) : Build Expr := (Fact.pos x.first).pf

def multiply (p q : Point) : Point :=
  let x := p.x*q.x
  let l := p.l+q.l
  ⟨x,l,do
    t.ap ``assemble #[← vl p.x, ← vl q.x, ← vl x, ← vl p.l, ← vl q.l, ← vl l,
      ← p.pf, ← q.pf, ← pos p.x, ← pos q.x, ← mulOk p.x q.x, ← addOk p.l q.l]⟩

def divide (p q : Point) : Point :=
  let x := Vec.const (p.x.first/q.x.first)
  let l := p.l + -q.l
  ⟨x,l,do
    t.ap ``ratio #[← vl p.x, ← vl q.x, ← vl x, ← vl p.l, ← vl q.l, ← vl l,
      ← p.pf, ← q.pf, ← pos x, ← pos q.x, ← mulOk x q.x, ← addOk l q.l]⟩

def twoBounds (p : Point) : Array Fact :=
  let u := Vec.const (69314719/100000000)
  let v := Vec.const (69314718/100000000)
  let a := u + -p.l
  let b := p.l + -v
  #[⟨⟨a,.gt⟩,{pf := do t.ap ``log2Upper #[← vl p.l, ← vl a, ← p.pf, ← addOk a p.l]}⟩,
    ⟨⟨b,.gt⟩,{pf := do t.ap ``log2Lower #[← vl p.l, ← vl b, ← p.pf, ← addOk b v]}⟩]

def numFact (x y a b : Nat) (p q : Point) : Fact :=
  let u := Vec.scale a p.l
  let v := Vec.scale b q.l
  let d := v + -u
  ⟨⟨d,.gt⟩,{pf := do
    t.ap ``numCmp #[mkRawNatLit x, mkRawNatLit y, mkRawNatLit a, mkRawNatLit b,
      ← vl p.l, ← vl q.l, ← vl u, ← vl v, ← vl d, ← p.pf, ← q.pf,
      ← pos p.x, ← pos q.x, ← mulOk (.const a) p.l, ← mulOk (.const b) q.l, ← addOk d u,
      rflTrue]}⟩

def bounds (n : Nat) (two p : Point) : Array Fact :=
  if n == 2 then t.twoBounds p
  else if n.log2 >= 250000 then #[]
  else
    -- n odd and > 1; compare powers directly.
    let k := 250000/(n.log2+1)
    let j := (n^k).log2
    #[t.numFact 2 n j k two p, t.numFact n 2 k (j+1) p two]

end Theory

/-- Strip all copies of n (>1) from positive x. -/
partial def strip (x n : Nat) : Nat × Nat :=
  if n <= 1 || x < n || x%n != 0 then (x,0)
  else
    let (y,k) := strip x (n*n)
    if y%n == 0 then (y/n,k+k+1) else (y,k+k)

/-- Pairwise coprime integer generators by gcd refinement. -/
def bases (xs : Array Nat) : Work (Array Nat) := do
  let mut xs := xs
  let mut as := #[]
  while !xs.isEmpty do
    let x := xs.back!
    xs := xs.pop
    if x <= 1 then continue
    let mut keep := true
    for i in [:as.size] do
      spend 2
      let a := as[i]!
      let d := x.gcd a
      if d == 1 then continue
      if d == a then
        xs := xs.push (strip x d).1
      else
        as := as.eraseIdx! i
        xs := ((xs.push (strip a d).1).push (strip x d).1).push d
      keep := false
      break
    if keep then as := as.push x
  return as

structure Points where
  theory : Theory
  map : Std.HashMap Vec Point := {}
  /-- preferred points (one per sign pair) -/
  all : Array Point := #[]
  facts : Array Fact := #[]
  /-- for each extra atom to represent lg(x) -/
  logs : Array Vec := #[]
  atomStart : Nat
  nums : Std.HashMap Nat Point := {}
  gen : Array Nat := #[]

namespace Points

def get! (s : Points) (x : Vec) := s.map[x]!

abbrev Make := StateT Points Work

def fresh (x : Vec) : Make Point := do
  let i := (← get).atomStart + (← get).logs.size
  let t := (← get).theory
  modify fun s => {s with logs := s.logs.push x}
  return ⟨x, .var (Key.atom i), do t.ap ``linkAtom #[← vl x]⟩

def memo (p : Point) : Make Point := do
  return {p with pf := p.pf.memo (← mkFreshId)}

def save (p : Point) : Make Unit := do
  let p ← memo p
  if let some q := (← get).map[p.x]? then
    if p.l != q.l then
      modify fun s => {s with facts := s.facts.push (s.theory.same p q)}
    return
  modify fun s => {s with map := (s.map.insert (-p.x) (s.theory.neg p)).insert p.x p, all := s.all.push p}

/-- Multiply integer points with caching. -/
def combine (p q : Point) : Make Point := do
  let n := p.x.first.num.toNat * q.x.first.num.toNat
  if let some r := (← get).nums[n]? then return r
  spend (1+p.l.size+q.l.size)
  let r ← memo <| (← get).theory.multiply p q
  modify fun s => {s with nums := s.nums.insert n r}
  return r

partial def power (p : Point) (k : Nat) : Make Point := do
  if k <= 1 then return p
  let u ← power p (k/2)
  let v ← combine u u
  if k%2 == 1 then combine v p else return v

def integer (x : Nat) : Make Point := do
  if let some r := (← get).nums[x]? then return r
  if x == 1 then return (← get).theory.one
  let mut x := x
  let mut ps := #[]
  for n in (← get).gen do
    spend 1
    let (y,k) := strip x n
    if k != 0 then
      ps := ps.push (← power (← get).nums[n]! k)
      x := y
      if x == 1 then break
  if x != 1 then throwError "lcash: internal error (not factored)"
  -- balanced by queue
  let mut i := 0
  while i+1 < ps.size do
    ps := ps.push (← combine ps[i]! ps[i+1]!)
    i := i+2
  return ps.back!

def numeric (xs : Array Rat) : Make Unit := do
  let mut ns : Std.HashSet Nat := {2}
  for x in xs do ns := (ns.insert x.num.natAbs).insert x.den
  let bs ← bases ns.toArray
  modify fun s => {s with gen := bs}
  for n in bs do
    let p ← fresh (.const n)
    modify fun s => {s with nums := s.nums.insert n p}
  for n in bs do
    modify fun s => {s with facts := s.facts ++ s.theory.bounds n s.nums[2]! s.nums[n]!}
  for x in xs do
    if (← get).map.contains (.const x) then continue
    let p ← integer x.num.natAbs
    if x.den == 1 then save p
    else save <| (← get).theory.divide p (← integer x.den)

/-- Index given polynomials, both signs, preferring given log points as
representatives except for numeric. -/
def create (t : Theory) (atomStart : Nat) (given : Array Point) (xs : Array Vec) :
    Work Points := do
  let xs := xs ++ given.map (·.x)
  let go : Make Unit := do
    save t.zero
    save t.one
    numeric <| xs.filterMap (·.asConst?)
    for p in given do save p
    for x in xs do
      if !(← get).map.contains x then save (← fresh x)
  return (← go {theory := t, atomStart}).2

/-- Add the extra atoms to the certificate world. -/
def extend (s : Points) (w : World) : World :=
  let extra := Build.finish w <| s.logs.mapM fun x => do s.theory.ap ``Lg #[← vl x]
  { w with atoms := w.atoms ++ extra }
