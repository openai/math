module

public import OAI.NumberTheory.RankCircuits.Trop.Operations
public meta import OAI.NumberTheory.RankCircuits.XTrop.Normal

/-!
Support for pair generation. Add variables for products of existing
variables ("factors"), with both polynomial representations and
multiplicative constraints.

If there is a lot of noise it can be important to pick these carefully!

We take one representative up to scaling. We can also augment
with a few new factors such as x-y for x²-y², or a product of
denominators.
-/

namespace OAI.NumberTheory.RankCircuits.Tropic.X

public theorem clearEq (k : Kit) (x y z : k.K) (h : x⁻¹=y)
    (n : ¬ Good k false false x) : Good k false false ((x*y-1)*z) :=
  show (x*y-1)*z = 0 from by rw [← h, mul_inv_cancel₀ n, sub_self, zero_mul]

public meta section

open Lean
open Cash (Vec)
open Cash.Key

abbrev Ks := Std.HashSet Nat

def engaged (p : Problem) (x : Var) : Bool :=
  let inUse (l : Lit) :=
    let a := p.sat.atoms[l.atom]!
    !(a.posOcc.isEmpty && a.negOcc.isEmpty)
  inUse x.zero || inUse x.nn || inUse x.np

structure Aug where
  p : Problem
  a : Atlas
deriving Inhabited

namespace Aug

abbrev size (s : Aug) := s.a.forms.size

@[inline] def form (s : Aug) (i : Nat) := s.a.forms[i]!

private def mulExpr (f : FieldCtx) (x y : Expr) : Expr := mkApp2 (f.fn ``Op.mul) x y

/-- All caller factor-pair operations must check size and degree.
Key encoding: degree must stay below 2³¹. -/
def canProduct (x y : Form) : Bool :=
  x.canMul y && x.degree + y.degree ≤ 1600000000

def product (s : Aug) (i j : Nat) : Aug :=
  let x := s.form i
  let y := s.form j
  let f := s.p.f
  let e := mulExpr f x.v.e y.v.e
  let h := f.rfl e
  let (v,p) := (Input.newVar e).run s.p
  let (_,p) := (Input.mul x.v y.v v h).run p
  ⟨p,s.a.push (Form.mul f v x y h)⟩

private def bin (s : Aug) (i j : Var) (sub : Bool) : Aug :=
  let x := s.form i.idx
  let y := s.form j.idx
  let f := s.p.f
  let e := mkApp2 (f.fn (if sub then ``Op.sub else ``Op.add)) i.e j.e
  let (v,p) := (Input.newVar e).run s.p
  let w := if sub then Form.sub f v x y (mkApp2 (f.fn ``Op.subRow) i.e j.e)
    else Form.add f v x y (f.rfl e)
  ⟨p,s.a.push w⟩

/-- Line up operands under comparisons, for monotonicity of products. -/
def extra (s : Aug) (recipes : Std.HashMap Nat Dag.Recipe) : Aug := Id.run do
  let cap := s.size*2 + 100
  let mut inv : Std.HashMap Nat Var := {}
  for row in s.p.mag do
    if let .eq (.inv x y _) := row then inv := inv.insert y.idx x
  let mut work := recipes.fold (init:=#[]) fun a _ r =>
    if let .sub x y _ := r then a.push (x,y) else a
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut s := s
  let mut i := 0
  while i < work.size && i < cap && s.size < cap do
    let (x,y) := work[i]!
    i := i+1
    if x.idx == y.idx || seen.contains (x.idx,y.idx) then continue
    seen := seen.insert (x.idx,y.idx)
    match recipes[x.idx]?,recipes[y.idx]? with
    | some (.scale a _ m _), _ =>
      if m != 0 then work := work.push (a,y)
    | _, some (.scale a _ m _) =>
      if m != 0 then work := work.push (x,a)
    | some (.add a b _), some (.add c d _)
    | some (.sub a b _), some (.sub c d _) =>
      work := (work.push (a,c)).push (b,d)
    | some (.mul a b _), some (.mul c d _) =>
      let (c,d) := if a.idx == d.idx || b.idx == c.idx then (d,c) else (c,d)
      work := (work.push (a,c)).push (b,d)
      if a.idx == b.idx && c.idx == d.idx then
        s := (s.bin a c true).bin a c false
      else
        if a.idx != c.idx then s := s.bin a c true
        if b.idx != d.idx then s := s.bin b d true
    | none, none =>
      if let some a := inv[x.idx]? then
        if let some c := inv[y.idx]? then
          s := s.bin a c true
          work := work.push (a,c)
    | _, _ => pure ()
  return s

structure Den where
  base : Nat
  lm : Nat
  inv : Nat
  atom : Nat
  proof : Expr
deriving Inhabited

def Den.rule (d : Den) := d.lm+d.atom

def leading (p : Vec) : Nat :=
  p.fold (fun m k _ =>
    if degree k > degree m || (degree k == degree m && k > m) then k else m) 0

def denominators (s : Aug) : Array Den :=
  s.p.mag.filterMap fun
    | .eq (.inv x y h) =>
      let p := (s.form x.idx).poly
      if p.isZero then none else
        some ⟨x.idx,leading p,y.idx,(s.form y.idx).poly.key,h⟩
    | _ => none

/-- Append equation (x*y-1) m = 0, activated when x ≠ 0.
Used for reducing moments containing LM(x) y. -/
def clear (s : Aug) (d : Den) (m : Nat) : Aug :=
  let f := s.p.f
  let x := s.form d.base
  let y := s.form d.inv
  let p := Vec.var m
  let em := (Cash.vl p ⟨⟨f.u,f.type,f.fn ``NF.setup⟩,s.a.atoms⟩ {}).1
  let u := mulExpr f x.v.e y.v.e
  let one := s.p.one.e
  let w := mkApp2 (f.fn ``Op.sub) u one
  let e := mulExpr f w em
  let (v,prob) := (Input.newVar e).run s.p
  let pf := mkApp4 (f.fn ``clearEq) x.v.e y.v.e em d.proof
  let (_,prob) := (Input.fact #[x.v.nz] v.zero pf).run prob
  -- Intermediate forms not registered.
  let ux := Form.mul f {v with e := u} x y (f.rfl u)

  let wx := Form.sub f {v with e := w} ux (s.form 1)
    (mkApp2 (f.fn ``Op.subRow) u one)
  let mx : Form := ⟨{v with e := em},p,pure (f.rfl em),degree m,0⟩
  ⟨prob,s.a.push (Form.mul f v wx mx (f.rfl e))⟩

structure Factors where
  /-- Representatives up to scaling. 1 or 0 for constants. -/
  rep : Array Nat := #[]
  active : Ks := {}
  seen : Std.HashMap Vec Nat := {}

def Factors.push (fs : Factors) (x : Form) (take : Bool) : Factors :=
  let p := x.poly.monic.1
  let (i,seen) := match fs.seen[p]? with
    | some i => (i,fs.seen)
    | none => (x.v.idx,fs.seen.insert p x.v.idx)
  ⟨fs.rep.push i, if take then fs.active.insert i else fs.active, seen⟩

def factors (s : Aug) (hints : Ks) (n : Nat) : Factors :=
  s.a.forms.foldl (fun fs x =>
    fs.push x (engaged s.p x.v || hints.contains x.v.idx || x.v.idx ≥ n)) {}

/-- Sign-bit mask (within each exponent). -/
def mask (s : Aug) : Nat :=
  let ones := ((1 <<< (32*s.a.atoms.size))-1) / ((1 <<< 32)-1)
  ones <<< (128+31)

/-- Divisibility on monomial keys via digitwise comparison. -/
def divides (mask a b : Nat) : Bool :=
  a ≤ b && (b-a) &&& mask == 0

def key (i j : Nat) := (min i j, max i j)

private def wanted (mask : Nat) (den : Array Den) (fs : Factors) (p : Vec)
    (clear : Bool) : List Nat :=
  Id.run do
    let mut want := []
    for d in den do
      let i := fs.rep[(if clear then d.base else d.inv)]!
      let t := if clear then d.atom else d.lm
      if i < 2 || t == 0 || want.contains i then continue
      let count := p.fold (fun count k _ =>
        if count ≥ 2 || !divides mask t k then count
        else if divides mask t (k-t) then 2 else 1) 0
      for _ in [:count] do want := i::want
      if want.length > 6 then return []
    return want

/-- Suggested pairs from denominator analysis. -/
private def suggestions (s : Aug) (den : Array Den) (fs : Factors)
    (minSize maxSize : Nat) (all : Bool) : Array (Nat × List Nat) :=
  let mask := s.mask
  s.a.forms.foldl (init := #[]) fun arr x =>
    let i := x.v.idx
    let p := x.poly
    if fs.rep[i]! != i || i < 2 || p.size < minSize || p.size > maxSize ||
        !(all || fs.active.contains i) then arr
    else [true,false].foldl (fun a flag =>
      match wanted mask den fs p flag with
      | [] => a
      | w => a.push (i,w)) arr

structure Bundles where
  s : Aug
  fs : Factors
  pairs : Array (Nat × Nat) := #[]
  table : Std.HashMap (Nat × Nat) Nat := {}

private def Bundles.need (b : Bundles) (i j : Nat) : Bundles :=
  {b with pairs := b.pairs.push (key i j)}

private def Bundles.both (b : Bundles) (i j k : Nat) : Bundles :=
  if let some h := b.table[key j k]? then b.need i h else
  let x := b.s.form j
  let y := b.s.form k
  if !canProduct x y then b else
  let p := ((x.poly * y.poly).monic).1
  let (h,b) :=
    if let some h := b.fs.seen[p]? then
      (h,{b.need j k with fs := {b.fs with active := b.fs.active.insert h}})
    else
      let h := b.s.size
      let s := b.s.product j k
      (h,{b with s, fs := b.fs.push (s.form h) true})
  {b.need i h with table := b.table.insert (key j k) h}

def bundles (s : Aug) (den : Array Den) (fs : Factors) (maxSize : Nat) (all : Bool)
    (limit : Nat) : Bundles :=
  let start := { s := s, fs := fs : Bundles }
  if den.isEmpty || den.size > 128 then start else
  (suggestions s den fs 2 maxSize all).foldl (init:=start) fun b (i,w) =>
    if b.pairs.size ≥ limit then b else
    match w with
    | [j] => b.need i j
    | [j,k] => b.both i j k
    | _ => if all then w.foldl (fun t j => t.need i j) b else b

end Aug
end
end OAI.NumberTheory.RankCircuits.Tropic.X
