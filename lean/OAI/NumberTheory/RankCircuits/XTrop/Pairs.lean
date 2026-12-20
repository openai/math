module

public meta import OAI.NumberTheory.RankCircuits.XTrop.Augment

/-!
Select products of factors to use, based on monomials touched.

Imagine seeking a certificate by summing signed multiples of products
with known signs or sufficiently small magnitude. A cancelling sum.
We'll roughly try to make products available if needed to cancel some
monomial in their expansion...

Start with monomials occurring in the input. If a pair's product expansion
touches one of them at full degree (or at lower degree, at higher settings)
we may add it, and then any of its monomials.

Also, to help with inverses:
* If a factor touches a denominator, we may suggest multiplying by it,
  and some other heuristics (see Augment).
* Given the inverse u of a polynomial p, activated on p nonzero we can
  reduce moments containing LM(p)*u. We follow (some) such reductions
  while exploring monomials.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X.Pairs
open Lean Aug
open Cash (Vec)
open Cash.Key

structure Config where
  tier : Nat
  limit : Nat

namespace Config
def on (c : Config) := c.tier != 0 && c.limit != 0
def thin (c : Config) : Bool := c.tier ≤ 1
def broad (c : Config) : Bool := c.tier ≥ 3
def heavy (c : Config) : Bool := c.tier ≥ 4
def width (c : Config) : Nat :=
  if c.heavy then 32 else if c.broad then 8 else 4
def narrow (c : Config) : Nat := if c.thin then 1 else c.width / 2
end Config

private structure Slot where
  i : Nat
  narrow : Bool
  top : Bool

private structure Index where
  /-- Monomial → factors in which it occurs. -/
  users : Std.HashMap Nat (Array Slot) := {}
  /-- Leading variable → monomials. -/
  lead : Std.HashMap Nat (Array Nat) := {}

private def index (c : Config) (s : Aug) (fs : Factors) : Index :=
  let users := s.a.forms.foldl (init:=( {} : Std.HashMap Nat (Array Slot))) fun us x =>

    let i := x.v.idx
    if i < 2 || fs.rep[i]! != i || x.poly.size > c.width ||
        !(c.broad || fs.active.contains i) then us else
    let d := degree (leading x.poly)
    x.poly.fold (fun us k _ =>
      let top := degree k == d
      if k == 0 || !(c.broad || top) then us else
      us.alter k fun slots =>
        some ((slots.getD #[]).push ⟨i,x.poly.size ≤ c.narrow,top⟩)) us
  let lead := users.fold (init:=( {} : Std.HashMap Nat (Array Nat))) fun l k _ =>
    l.alter (var k) fun ks => some ((ks.getD #[]).push k)
  ⟨users,lead⟩

private structure Context where
  c : Config
  s : Aug
  index : Index
  den : Array Den
  mask : Nat
  seeds : Nat

abbrev Pair := Nat × Nat

private structure Walk where
  keys : Array Nat := #[]
  seen : Ks := {}
  done : Std.HashSet Pair := {}
  mono : Ks := {}
  pairs : Array Pair := #[]
  eqns : Array (Den × Nat) := #[]
  scans : Nat := 0

namespace Walk

private def keyIn (w : Walk) (k : Nat) : Walk :=
  if k == 0 || w.seen.contains k then w
  else {w with keys := w.keys.push k, seen := w.seen.insert k}

private def init (s : Aug) : Walk :=
  s.a.forms.foldl (fun w x => x.poly.fold (fun z k _ => z.keyIn k) w) ({} : Walk)

private def skip (s : Aug) (w : Walk) (fs : Factors) : Walk :=
  s.p.mag.foldl (init:=w) fun w r =>
    if let .eq (.mul x y _ _) := r then
      let i := fs.rep[x.idx]!
      let j := fs.rep[y.idx]!
      if i < 2 || j < 2 then w else
      let w := {w with done := w.done.insert (key i j)}
      match (s.form i).poly, (s.form j).poly with
      | .one k _, .one m _ => {w with mono := w.mono.insert (k+m)}
      | _,_ => w
    else w

private def ask (ctx : Context) (w : Walk) (q : Pair) (dedup : Bool) : Walk := Id.run do
  if w.done.contains q || w.pairs.size ≥ ctx.c.limit then return w
  let w := {w with done := w.done.insert q}
  let x := ctx.s.form q.1
  let y := ctx.s.form q.2
  if !canProduct x y then return w
  match x.poly,y.poly with
  | .one k _, .one m _ =>
    if dedup && w.mono.contains (k+m) then return w
    return {w.keyIn (k+m) with mono := w.mono.insert (k+m), pairs := w.pairs.push q}
  | _, _ =>
    let w := {w with pairs := w.pairs.push q}
    return (x.poly * y.poly).fold (fun w k _ => w.keyIn k) w

private def full (ctx : Context) (w : Walk) : Bool :=
  w.pairs.size ≥ ctx.c.limit || w.scans ≥ 500000

private def expand (ctx : Context) (w : Walk) (k : Nat) (top tight : Bool) : Walk := Id.run do
  if degree k < 2 then return w
  let mut w := w

  for m in ctx.index.lead[var k]?.getD #[] do
    if w.full ctx then return w
    w := {w with scans := w.scans+1}
    if let some ys := ctx.index.users[k-m]? then
      for x in ctx.index.users[m]! do
        if w.full ctx then return w
        w := {w with scans := w.scans + ys.size}
        if top && !x.top then continue
        for y in ys do
          if tight && !(x.narrow && y.narrow) then continue
          if (top && !y.top) || !(x.narrow || y.narrow) then continue
          w := w.ask ctx (key x.i y.i) (!ctx.c.heavy)
  return w

private def edge (ctx : Context) (w : Walk) (d : Den) (k : Nat) : Walk :=
  let m := k-d.rule
  let w := {w.keyIn m with eqns := w.eqns.push (d,m)}
  (ctx.s.form d.base).poly.fold (fun w j _ => w.keyIn (m+d.atom+j)) w

private def step (ctx : Context) (w : Walk) (i : Nat) : Walk := Id.run do
  let seed := i < ctx.seeds
  let k := w.keys[i]!
  let mut w := w
  let mut red := false
  if ctx.den.size * i < 500000 then
    for d in ctx.den do
      if w.eqns.size ≥ 600 + ctx.c.limit then break
      if divides ctx.mask d.rule k then
        red := true
        w := w.edge ctx d k
  if ctx.c.on && (seed || !red || ctx.c.heavy) && !w.full ctx then
    let top := !(ctx.c.heavy || (ctx.c.broad && seed))
    w := w.expand ctx k top (!seed && ctx.c.thin)
  return w

private def run (ctx : Context) (w : Walk) :
    CoreM (Array Pair × Array (Den × Nat)) := do
  let mut w := w
  let mut i := 0
  while i < w.keys.size do
    Core.checkSystem "xtrop products"
    w := w.step ctx i
    i := i+1
  return (w.pairs,w.eqns)
end Walk

structure Plan where
  s : Aug
  /-- Variables from here on are special (equations only). -/
  regular : Nat

private def begin (s : Aug) (den : Array Den) (recipes : Std.HashMap Nat Dag.Recipe)
    (hints : Ks) (c : Config) : Context × Walk :=
  let mask := s.mask
  if !c.on then
    let ctx := ⟨c,s,{},den,mask,0⟩
    (ctx, if den.isEmpty then {} else Walk.init s)
  else
    let n := s.size
    let s := s.extra recipes
    let fs := s.factors hints n
    let b := s.bundles den fs c.width c.broad c.limit
    let w := (Walk.init b.s).skip b.s b.fs
    let ctx := ⟨c,b.s,index c b.s b.fs,den,mask,w.keys.size⟩
    (ctx,b.pairs.foldl (fun w q => w.ask ctx q false) w)

def plan (s : Aug) (recipes : Std.HashMap Nat Dag.Recipe) (hints : Ks)
    (c : Config) : CoreM Plan := do
  let (ctx,w) := begin s s.denominators recipes hints c
  let (pairs,eqns) ← w.run ctx
  let s := pairs.foldl (fun s q => s.product q.1 q.2) ctx.s
  let regular := s.size
  return ⟨eqns.foldl (fun s (d,m) => s.clear d m) s,regular⟩

end OAI.NumberTheory.RankCircuits.Tropic.X.Pairs
