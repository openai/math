module

public import OAI.Tactic.Langlands.Grows.Comparator

/-!
# Polynomial and exponent bound combinators
-/

public meta section
open Lean

namespace OAI.Tactic.Langlands.Grows

/-- Expression with exact polynomial image. -/
structure Coord where
  x : Expr
  p : Poly
  eqn : Expr
  deriving Inhabited

namespace Coord

def canon (p : Poly) : Coord := ⟨p.e, p, app ``refl' #[p.e]⟩

instance : Zero Coord := ⟨canon 0⟩
instance : One Coord := ⟨⟨mkConst ``one, 1, mkConst ``oneRep⟩⟩

def natural (n : Nat) : Coord :=
  let a := mkRawNatLit n
  ⟨app ``cn #[a], .const n, if n == 0 then mkConst ``cnZero else app ``cnRep #[a]⟩

def atomAt (i : Nat) (x : Expr) : Coord :=
  ⟨x, .push 1 (.cons i x 1) 0, app ``atomRep #[x]⟩

/-- Replace expression using proof `y = x`. -/
def change (y e : Expr) (u : Coord) : Coord :=
  ⟨y, u.p, app ``trans' #[y, u.x, u.p.e, e, u.eqn]⟩

def bin (f thm : Name) (norm : Poly → Poly → Poly × Expr) (u v : Coord) : Coord :=
  let (r, e) := norm u.p v.p
  ⟨app f #[u.x, v.x], r,
    app thm #[u.x, v.x, u.p.e, v.p.e, r.e, u.eqn, v.eqn, e]⟩

instance : Add Coord := ⟨bin ``plus ``plusEq Poly.add⟩
instance : Sub Coord := ⟨bin ``minus ``minusEq Poly.sub⟩

def mul? (u v : Coord) : Option Coord :=
  if u.p.size * v.p.size > 24 then none else some (bin ``times ``timesEq Poly.mul u v)

def le? (u v : Coord) : M (Option Expr) := do
  return (← polyLe? u.p v.p).map fun h =>
    app ``leMove #[u.x, v.x, u.p.e, v.p.e, u.eqn, v.eqn, h]

def lePoly (u : Coord) : Expr := app ``eqLE #[u.x, u.p.e, u.eqn]
def gePoly (u : Coord) : Expr := app ``eqGE #[u.x, u.p.e, u.eqn]

end Coord

def valE (x : Expr) := app ``val #[x]
def litE (n : Nat) := app ``lit #[mkRawNatLit n]
def Bnd.c (a : Bnd) := Coord.canon a.p

def upperVia (x : Expr) (u : Coord) (h : Expr) : Bnd :=
  ⟨u.p, leTrans x u.x u.p.e h u.lePoly⟩

def lowerVia (x : Expr) (u : Coord) (h : Expr) : Bnd :=
  ⟨u.p, leTrans u.p.e u.x x u.gePoly h⟩

def packUp (x : Expr) (u : Coord) (h : Expr) : Bnd :=
  ⟨u.p, app ``upEq #[x, u.x, u.p.e, u.eqn, h]⟩

def packLo (x : Expr) (u : Coord) (h : Expr) : Bnd :=
  ⟨u.p, app ``loEq #[x, u.x, u.p.e, u.eqn, h]⟩

def viaUp (x y h : Expr) (a : Bnd) : Bnd := ⟨a.p, app ``upVia #[x, y, a.p.e, h, a.h]⟩
def viaLo (x y h : Expr) (a : Bnd) : Bnd := ⟨a.p, app ``loVia #[x, y, a.p.e, h, a.h]⟩

def sameUp (x y e : Expr) := viaUp x y (app ``eqLE #[x, y, e])
def sameLo (x y e : Expr) := viaLo x y (app ``eqGE #[x, y, e])

def upTo (x : Expr) (a : Bnd) (p : Poly) (h : Expr) : Expr :=
  app ``up_move #[x, a.p.e, p.e, a.h, h]
def loTo (x : Expr) (a : Bnd) (p : Poly) (h : Expr) : Expr :=
  app ``lo_move #[x, a.p.e, p.e, a.h, h]

def addUp? (x y : Expr) (a b : Bnd) : M (Option Bnd) := do
  let some (p, h, k) ← polyMax? a.p b.p | return none
  return some (packUp (app ``plus #[x, y]) (Coord.canon p + 1)
    (app ``upAdd #[x, y, p.e, upTo x a p h, upTo y b p k]))

/-- Prefer stronger lower bound when comparable. -/
def bestLo (u v : Option Bnd) : M (Option Bnd) := do
  let some a := u | return v
  let some b := v | return u
  return if (← polyLe? a.p b.p).isSome then v else u

def bestUp (u v : Option Bnd) : M (Option Bnd) := do
  let some a := u | return v
  let some b := v | return u
  return if (← polyLe? b.p a.p).isSome then v else u

/-- For modest literals only. -/
def litUp (n : Nat) : Bnd :=
  let k := if n < 2 then 0 else (n-1).log2+1
  packUp (valE (litE n)) (.natural k)
    (app ``lit_up #[mkRawNatLit n, mkRawNatLit k, mkConst ``bitTrue])

def litLo? (n : Nat) : Option Bnd :=
  if n == 0 then none
  else some (packLo (valE (litE n)) (.natural n.log2)
    (app ``lit_lo #[mkRawNatLit n, mkRawNatLit n.log2, mkConst ``bitTrue]))

/-- From an affine bound obtain exponent bound (useful for logs). -/
partial def polyUp? (p : Poly) : M (Option Bnd) := do
  let (a, m)::_ := p.ts | return some ⟨0, mkConst ``upZero⟩
  let q := p.tail!
  let info ← monInfo m
  if a < 0 then
    let h := app ``dropTerm #[predLit a, m.e, q.e, info.nn]
    return (← polyUp? q).map (viaUp p.e q.e h)
  let some c := info.up | return none
  let n := mkRawNatLit a.natAbs
  let x := valE (litE a.natAbs)
  let y := app ``times #[x, m.e]
  let b := mulUp x m.e info.nn (litUp a.natAbs) c
  if q.ts.isEmpty then
    return some (sameUp p.e y (app ``posLast #[n, m.e]) b)
  let some t ← polyUp? q | return none
  let some b ← addUp? y q.e b t | return none
  if b.p.big then return none
  return some (sameUp p.e (app ``plus #[y, q.e]) (app ``posTerm #[n, m.e, q.e]) b)

def lowerViaHalf? (x y : Coord) (l : Bnd) : M (Option Bnd) := do
  if let some h ← y.le? x then return some (viaLo x.x y.x h l)
  return (← y.le? (x+x)).map fun h =>
    packLo x.x (l.c - 1) (app ``loHalf #[x.x, y.x, l.p.e, h, l.h])

def polyLo? (p : Poly) : M (Option Bnd) := do
  let mut best := none
  for (a, m) in p.ts do
    let some l := litLo? a.toNat | continue
    let some b := (← monInfo m).lo | continue
    let x := valE (litE a.toNat)
    let t := Poly.push a m 0
    let l := sameLo t.e (app ``times #[x, m.e]) (app ``posLast #[mkRawNatLit a.toNat, m.e])
      (mulLo x m.e l b)
    best ← bestLo best (← lowerViaHalf? (.canon p) (.canon t) l)
  return best

def upperUp? (x : Expr) (u : Bnd) : M (Option Bnd) :=
  return (← polyUp? u.p).map (viaUp x u.p.e u.h)

def lowerLo? (x : Expr) (l : Bnd) : M (Option Bnd) :=
  return (← polyLo? l.p).map (viaLo x l.p.e l.h)

end OAI.Tactic.Langlands.Grows

/-!
## Value summaries and setting the scales
-/

namespace OAI.Tactic.Langlands.Grows

/-- Summary of a parsed size term.

* `seq`: expression of type `N`, definitionally equal to the input,
  now using backend wrappers such as `addN`.
* `fixed` true only if the sequence is definitionally constant.
* `up`, `lo`: polynomials carrying proofs of `Up (val seq) polynomial`
  etc., when available.
* `dy`: proof of `Dy seq` if available (exact power of two).
-/
structure Raw where
  seq : Expr
  fixed : Bool := false
  up : Option Bnd := none
  lo : Option Bnd := none
  dy : Option Expr := none
  deriving Inhabited

/-- Finished summary includes polynomial image for the value itself.
Where no useful image comes naturally (or it's growing too big),
we can always just declare the value a new atom. -/
structure Val extends Raw where
  c : Coord
  deriving Inhabited

def Raw.x (r : Raw) := valE r.seq

def rawBin (op : Name) (u v : Val) : Raw where
  seq := app op #[u.seq, v.seq]
  fixed := u.fixed && v.fixed

def fits (a : Bnd) := !a.p.big

def gamma : M Coord := return .atomAt 0 (← refScale).g

/-- Getting an exponent bound ready to store on an atom. For the
soft bound, constants are special-cased with exponent 0. -/
def makeInfo (s : RefScale) (r : Raw) (sm : Option Expr) : ScaleInfo :=
  let x := r.x
  let wu := if let some h := sm then
      some ⟨0, app ``soft_up_small #[x, s.g, s.hg, h]⟩
    else r.up.map (s.softUp x)
  let wl := r.lo.map fun l =>
    s.softLo x <| if sm.isSome then
      ⟨0, app ``natLoZero #[r.seq, l.p.e, l.h]⟩ else l
  ⟨x, app ``val_nn #[r.seq], r.up, r.lo, wu, wl, sm⟩

def finish (r : Raw) (c : Option Coord := none) (upper lower : Option Bnd := none) : M Val := do
  let s ← refScale
  let sm := if r.fixed then some (app ``lit_small #[mkApp r.seq (mkRawNatLit 0)]) else none
  let mut up := r.up.filter fits
  if up.isNone then
    if let some h := sm then
      up := some (packUp r.x (← gamma) (app ``up_small #[r.x, s.g, s.hg, h]))
  let r := { r with up, lo := r.lo.filter fits }
  if let some c := c then
    if !c.p.big then return ⟨r, c⟩
  let i ← addAtom ⟨makeInfo s r sm, lower.filter fits, upper.filter fits⟩
  return ⟨r, .atomAt i r.x⟩

def literal (n : Nat) : Val :=
  let r : Raw := {
    seq := litE n
    fixed := true
    up := litUp n
    lo := litLo? n
    dy := if n == 2^n.log2 then
        some (app ``lit_dy #[mkRawNatLit n, mkRawNatLit n.log2, mkConst ``bitTrue])
      else none
  }
  ⟨r, (Coord.natural n).change r.x (app ``val_lit #[mkRawNatLit n])⟩

def Val.le? (u v : Val) : M (Option Expr) := do
  -- first via exponents, often cheap total compare
  if let some a := u.up then
    if let some b := v.lo then
      if let some h ← polyLe? a.p b.p then
        return some (app ``expCmp #[u.x, v.x, a.p.e, b.p.e, a.h, b.h, h])
  u.c.le? v.c

def Val.pos? (u : Val) : Option Expr :=
  u.lo.map fun l => app ``lo_pos #[u.x, l.p.e, l.h]

def dyDvd? (u v : Val) : M (Option Expr) := do
  let some a := u.dy | return none
  let some b := v.dy | return none
  return (← u.le? v).map fun h => app ``dy_dvd #[u.seq, v.seq, a, b, h]

def sameVal (r : Raw) (v : Val) (e : Expr) : Val where
  seq := r.seq
  fixed := r.fixed
  up := v.up.map (sameUp r.x v.x e)
  lo := v.lo.map (sameLo r.x v.x e)
  dy := v.dy.map fun h => app ``dy_via #[r.seq, v.seq, e, h]
  c := v.c.change r.x e

def highInfo (s : RefScale) (x hx : Expr) (lx : Coord) : ScaleInfo :=
  let u := packUp x lx (app ``high_up #[x, hx])
  let l := packLo x lx (app ``high_lo #[x, hx])
  ⟨x, app ``high_nn #[x, hx], some u, some l, some (s.softUp x u), some (s.softLo x l), none⟩

/-- Given sequence n with `High (val n)`, set up comparator and
values. Use γ = log(log n) (base 2). -/
def startArena (n hn : Expr) : Arena × Val :=
  let x := valE n
  let η := app ``log #[x]
  let hη := app ``high_log #[x, hn]
  let g := app ``log #[η]
  let hg := app ``high_log #[η, hη]
  let s : RefScale := ⟨g, hg⟩
  let gC := Coord.atomAt 0 g
  let terminal : ScaleInfo :=
    let l := Bnd.mk 0 (app ``lo_high #[g, hg])
    ⟨g, app ``high_nn #[g, hg], some (packUp g gC (app ``up_self #[g, hg])), some l,
      some ⟨0, app ``soft_up_self #[g, hg]⟩, some (s.softLo g l), none⟩
  let a := highInfo s η hη gC
  let b := highInfo s x hn (.atomAt 1 η)
  ({ s with atoms := #[⟨terminal, none, none⟩, ⟨a, none, none⟩, ⟨b, none, none⟩] },
   { seq := n, up := b.up, lo := b.lo, c := .atomAt 2 x })

end OAI.Tactic.Langlands.Grows

/-!
## Arithmetic operations on value summaries
-/

namespace OAI.Tactic.Langlands.Grows

def addVal (u v : Val) : M Val := do
  let r := rawBin ``addN u v
  if u.c.p.ts.isEmpty then
    return sameVal r v (app ``add_zero_l #[u.seq, v.seq, u.c.eqn])
  if v.c.p.ts.isEmpty then
    return sameVal r u (app ``add_zero_r #[u.seq, v.seq, v.c.eqn])
  let e := app ``val_add #[u.seq, v.seq]
  let mut up := none
  if let some a := u.up then
    if let some b := v.up then
      up := (← addUp? u.x v.x a b).map (sameUp r.x (app ``plus #[u.x, v.x]) e)
  let lo ← bestLo
    (u.lo.map (viaLo r.x u.x (app ``add_ge_l #[u.seq, v.seq])))
    (v.lo.map (viaLo r.x v.x (app ``add_ge_r #[u.seq, v.seq])))
  finish { r with up, lo } (some ((u.c+v.c).change r.x e))

def mulVal (u v : Val) : M Val := do
  let r := rawBin ``mulN u v
  if u.c.p.ts.isEmpty then
    return sameVal r (literal 0) (app ``mul_zero_l #[u.seq, v.seq, u.c.eqn])
  if v.c.p.ts.isEmpty then
    return sameVal r (literal 0) (app ``mul_zero_r #[u.seq, v.seq, v.c.eqn])
  let e := app ``val_mul #[u.seq, v.seq]
  let z := app ``times #[u.x, v.x]
  finish { r with
    up := do return sameUp r.x z e (mulUp u.x v.x (app ``val_nn #[v.seq]) (←u.up) (←v.up))
    lo := do return sameLo r.x z e (mulLo u.x v.x (←u.lo) (←v.lo))
    dy := do return app ``mul_dy #[u.seq, v.seq, ←u.dy, ←v.dy]
  } ((u.c.mul? v.c).map (.change r.x e))

/-- Limited polynomial expansion for small literal powers. Most are
best handled via exponents alone. -/
def powCoordCore? (u : Val) : Nat → Option Coord
  | 0 => some (Coord.change (valE (app ``powN #[u.seq, litE 0]))
      (app ``powZero #[u.seq]) 1)
  | n+1 => do
    let c ← powCoordCore? u n
    guard (!c.p.big)
    return .change (valE (app ``powN #[u.seq, litE (n+1)]))
      (app ``powSucc #[u.seq, mkRawNatLit n]) (← c.mul? u.c)

def powCoord? (u v : Val) : Option Coord := do
  guard <| v.seq.isAppOf ``lit
  let n ← v.seq.appArg!.rawNatLit?
  guard (n ≤ 2)
  powCoordCore? u n

def powVal (u v : Val) : M Val := do
  let r := rawBin ``powN u v
  if v.c.p.ts.isEmpty then
    return sameVal r (literal 1) (app ``pow_zero_eq #[u.seq, v.seq, v.c.eqn])
  finish { r with
    up := do
      let a ← u.up
      return packUp r.x (← a.c.mul? v.c)
        (app ``pow_up #[u.seq, v.seq, a.p.e, a.h])
    lo := do
      let a ← u.lo
      return packLo r.x (← a.c.mul? v.c)
        (app ``pow_lo #[u.seq, v.seq, a.p.e, a.h])
    dy := u.dy.map fun h => app ``pow_dy #[u.seq, v.seq, h]
  } (powCoord? u v)

def divVal (u v : Val) : M Val := do
  let r := rawBin ``divN u v
  let basic := app ``div_le #[u.seq, v.seq]
  let up := u.up.map fun a =>
    if let some b := v.lo then
      packUp r.x (a.c-b.c)
        (app ``div_up #[u.seq, v.seq, a.p.e, b.p.e, a.h, b.h])
    else viaUp r.x u.x basic a
  let h ← v.le? u
  let dy := do return app ``div_dy #[u.seq, v.seq, ←u.dy, ←v.dy, ←h]
  let lo := do
    let e ← h
    let a ← u.lo
    let b ← v.up
    let args := #[u.seq, v.seq, a.p.e, b.p.e, a.h, b.h]
    if let (some d, some f) := (u.dy, v.dy) then
      let dvd := app ``dy_dvd #[v.seq, u.seq, f, d, e]
      return packLo r.x (a.c-b.c) (app ``div_lo_dvd (args.push dvd))
    return packLo r.x (a.c-b.c-1) (app ``div_lo (args ++ #[←v.pos?, e]))
  finish { r with up, lo, dy } none (some (upperVia r.x u.c basic))

def subVal (u v : Val) : M Val := do
  let r := rawBin ``subN u v
  let raw := u.c-v.c
  let h := app ``val_sub_le #[u.seq, v.seq]
  let up := u.up.map (viaUp r.x u.x h)
  if let some le ← v.le? u then
    let c := raw.change r.x (app ``val_sub #[u.seq, v.seq, le])
    if !c.p.big then
      let up' ← upperUp? r.x ⟨c.p, c.lePoly⟩
      let up ← bestUp up up'
      let lo ← lowerLo? r.x ⟨c.p, c.gePoly⟩
      return ← finish { r with up, lo } (some c)
  else
    if let some le ← u.le? v then
      let c := Coord.change r.x (app ``val_sub_zero #[u.seq, v.seq, le]) 0
      let up := some (viaUp r.x c.p.e c.lePoly ⟨0, mkConst ``upZero⟩)
      return ← finish { r with up } (some c)
  finish { r with up } none (some (upperVia r.x u.c h))
    (some (lowerVia r.x raw (app ``val_sub_ge #[u.seq, v.seq])))

def logVal (ceil : Bool) (u : Val) : M Val := do
  let k := if ceil then mkConst ``Bool.true else mkConst ``Bool.false
  let r : Raw := { seq := app ``logN #[k, u.seq], fixed := u.fixed }
  if let (some a, some b, some d) := (u.up, u.lo, u.dy) then
    if a.p == b.p then
      let c : Coord := ⟨r.x, a.p, app ``log_dy_exact #[k, u.seq, a.p.e, d, a.h, b.h]⟩
      let up ← upperUp? r.x ⟨c.p, c.lePoly⟩
      let lo ← lowerLo? r.x ⟨c.p, c.gePoly⟩
      return ← finish { r with up, lo } (some c)
  let mut upper := none
  if let some a := u.up then
    if let some (p, h₁, h₂) ← polyMax? a.p 0 then
      upper := some (upperVia r.x (Coord.canon p+1)
        (app ``log_upper #[k, u.seq, p.e, h₂, upTo u.x a p h₁]))
  let lower := u.lo.map fun b =>
    lowerVia r.x (b.c-1) (app ``log_lower #[k, u.seq, b.p.e, b.h])
  upper := upper.filter fits
  let lower := lower.filter fits
  let up ← if let some t := upper then upperUp? r.x t else pure none
  let lo ← if let some t := lower then lowerLo? r.x t else pure none
  finish { r with up, lo } none upper lower

def maxVal (u v : Val) : M Val := do
  let r := rawBin ``maxN u v
  if let some h ← v.le? u then
    return sameVal r u (app ``max_pick_left #[u.seq, v.seq, h])
  if let some h ← u.le? v then
    return sameVal r v (app ``max_pick_right #[u.seq, v.seq, h])
  let lo ← bestLo
    (u.lo.map (viaLo r.x u.x (app ``max_left #[u.seq, v.seq])))
    (v.lo.map (viaLo r.x v.x (app ``max_right #[u.seq, v.seq])))
  let mut up := none
  if let (some a, some b) := (u.up, v.up) then
    if let some (p, h, k) ← polyMax? a.p b.p then
      up := some ⟨p, app ``maxBoth #[u.seq, v.seq, p.e, upTo u.x a p h, upTo v.x b p k]⟩
  finish { r with up, lo }

def polyMin? (p q : Poly) : M (Option (Poly × Expr × Expr)) := do
  if let some h ← polyLe? p q then return some (p, leRefl p.e, h)
  if let some h ← polyLe? q p then return some (q, h, leRefl q.e)
  let r := (p.sub (p.sub q).1.pos).1
  if r.big then return none
  let some h ← polyLe? r p | return none
  let some k ← polyLe? r q | return none
  return some (r, h, k)

def minVal (u v : Val) : M Val := do
  let r := rawBin ``minN u v
  if let some h ← u.le? v then
    return sameVal r u (app ``min_pick_left #[u.seq, v.seq, h])
  if let some h ← v.le? u then
    return sameVal r v (app ``min_pick_right #[u.seq, v.seq, h])
  let up ← bestUp
    (u.up.map (viaUp r.x u.x (app ``min_left #[u.seq, v.seq])))
    (v.up.map (viaUp r.x v.x (app ``min_right #[u.seq, v.seq])))
  let mut lo := none
  if let (some a, some b) := (u.lo, v.lo) then
    if let some (p, h, k) ← polyMin? a.p b.p then
      lo := some ⟨p, app ``minBoth #[u.seq, v.seq, p.e, loTo u.x a p h, loTo v.x b p k]⟩
  finish { r with up, lo }

/-- Otherwise opaque term, possibly with upper/lower hints. -/
def leafVal (seq : Expr) (fixed : Bool) (upper lower : Option (Val × Expr))
    (tighter : Option Bnd := none) : M Val :=
  let x := valE seq
  let up := upper.bind fun (v, h) => v.up.map (viaUp x v.x h)
  let lo := lower.bind fun (v, h) => v.lo.map (viaLo x v.x h)
  finish { seq, fixed, up, lo } none
    (tighter.orElse fun _ => upper.map fun (v, h) => upperVia x v.c h)
    (lower.map fun (v, h) => lowerVia x v.c h)

end OAI.Tactic.Langlands.Grows

/-!
## Front end for grows

* `solve`: reduce to `NoBad` on a sequence with `Index`.
* `solveBad`: traverse universal binders. As we go, introduce chosen
  sequences for the parameters in a putative counterexample. The
  introduced sequence variables are fvars; the index on each sequence
  is bvar #0.
* `solveEnd`: for the final Nat comparison, run the size estimator.

Hypotheses for inequalities/equalities don't get used in a big
constraint solver. Instead, we use a hypothesis to supply an
upper or lower bound or to eliminate an atom. A heuristic orientation
handles the case where both sides are opaque; avoid cycles.

Cache by syntax. Some limited weak head normalization on the way
in. Assume standard notation etc.; a guard to sanity-check matches
for e.g. multiplication sees the standard operation up to defeq,
without having to look at the actual operands.
-/

namespace OAI.Tactic.Langlands.Grows

open Lean.Meta

structure Parse where
  unfoldSet : NameSet
  deriving Inhabited

private def natTy := mkConst ``Nat
private def bindI (e : Expr) := mkLambda `i .default natTy e

/-- Limited head reduction, in particular avoiding evaluation of
arithmetic operations. May have loose bvars. -/
partial def Parse.head (s : Parse) (e : Expr) : MetaM Expr := withIncRecDepth do
  Core.checkSystem "grows (head)"
  let step f := s.head (mkAppN f e.getAppArgs)
  match e.getAppFn with
  | .mdata _ f => step f
  | .lam .. => if e.isApp then s.head e.headBeta else return e
  | .letE _ _ v b .. => step (b.instantiate1 v)
  | .fvar x =>
    if let some v := (← x.getDecl).value? then
      let v ← instantiateMVars v
      if !v.hasExprMVar then return ← step v
    return e
  | .const n us =>
    if s.unfoldSet.contains n then
      let d ← getConstInfo n
      if let .defnInfo d := d then
        let .safe := d.safety | throwError "grows unfolds ordinary definitions only"
        return ← step (d.value.instantiateLevelParams d.levelParams us)
    if let some p ← getProjectionFnInfo? n then
      if !p.fromClass && p.numParams < e.getAppNumArgs then
        let xs := e.getAppArgs
        let v ← s.head xs[p.numParams]!
        if v.isAppOf p.ctorName then
          if let some arg := v.getAppArgs[p.numParams+p.i]? then
            return ← s.head (mkAppN arg (xs.extract (p.numParams+1) xs.size))
    return e
  | _ => return e

inductive View where
  | num (n : Nat)
  | bin (fn : Val → Val → M Val) (x y : Expr)
  | log (ceil : Bool) (x : Expr)
  | leaf
  deriving Inhabited

private def binFn? (n : Name) : Option (Name × (Val → Val → M Val)) :=
  if n == ``HAdd.hAdd || n == ``Nat.add then some (``Nat.add, addVal)
  else if n == ``HMul.hMul || n == ``Nat.mul then some (``Nat.mul, mulVal)
  else if n == ``HPow.hPow || n == ``Nat.pow then some (``Nat.pow, powVal)
  else if n == ``HDiv.hDiv || n == ``Nat.div then some (``Nat.div, divVal)
  else if n == ``HSub.hSub || n == ``Nat.sub then some (``Nat.sub, subVal)
  else if n == ``Max.max || n == ``Nat.max then some (``Nat.max, maxVal)
  else if n == ``Min.min || n == ``Nat.min then some (``Nat.min, minVal)
  else none

private def tyOk (xs : Array Expr) := xs[0]?.any (·.isConstOf ``Nat)

/-- Sanity check at the syntax/interpretation boundary. The arguments
are terms with #0 for the index. -/
private def expect (x y : Expr) : MetaM Unit := do
  unless ← isDefEq (bindI x) (bindI y) do
    throwError "grows expected standard operations (expected: {bindI y})"

/-- On Nat-typed inputs, assuming standard instances and notation. -/
def view (e : Expr) : MetaM View := do
  if let some n := e.rawNatLit? then return .num n
  if let some n := e.nat? then
    expect e (mkRawNatLit n)
    return .num n
  let some n := e.getAppFn.constName? | return .leaf
  if n == ``Nat.zero then return .num 0
  if n == ``Nat.succ && e.getAppNumArgs == 1 then
    return .bin addVal e.appArg! (mkRawNatLit 1)
  if e.getAppNumArgs < 2 then return .leaf
  let x := e.appFn!.appArg!
  let y := e.appArg!
  if (n == ``Nat.clog || n == ``Nat.log) && (x.nat? == some 2 || x.rawNatLit? == some 2) then
    expect x (mkRawNatLit 2)
    return .log (n == ``Nat.clog) y
  let some (op, f) := binFn? n | return .leaf
  let targs := if n.getPrefix == ``Nat then 0
      else if n == ``Max.max || n == ``Min.min then 1 else 3
  if targs > 0 && (e.getAppNumArgs != targs+3 ||
      !(e.getAppArgs.extract 0 targs).all (·.isConstOf ``Nat)) then return .leaf
  expect e.appFn!.appFn! (mkConst op)
  return .bin f x y

inductive Relation where | le | lt | eq | ne | dvd
  deriving Inhabited

def comparison? (e : Expr) : MetaM (Option (Relation × Expr × Expr)) := do
  let some n := e.getAppFn.constName? | return none
  if e.getAppNumArgs < 2 then return none
  let x := e.appFn!.appArg!
  let y := e.appArg!
  if n == ``Nat.le then return some (.le, x, y)
  if n == ``Nat.lt then return some (.lt, x, y)
  if !tyOk e.getAppArgs then return none
  if n == ``Eq then return some (.eq, x, y)
  if n == ``Ne then return some (.ne, x, y)
  let check fn := expect e.appFn!.appFn! (mkConst fn)
  if n == ``LE.le then check ``Nat.le; return some (.le, x, y)
  if n == ``LT.lt then check ``Nat.lt; return some (.lt, x, y)
  if n == ``GE.ge then check ``natGE; return some (.le, y, x)
  if n == ``GT.gt then check ``natGT; return some (.lt, y, x)
  if n == ``Dvd.dvd then check ``natDvd; return some (.dvd, x, y)
  return none

def eventually? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``Filter.Eventually 3 && tyOk e.getAppArgs then
    expect e.appArg! (mkConst ``topNat)
    return some e.appFn!.appArg!
  return none

/-- Neighbor expression in a hint. -/
structure Edge where
  other : Expr -- Nat body with #0
  /-- Which proof lemma to apply, e.g. hintLE. -/
  fn : Name
  holds : Expr

structure Hints where
  eq? : Option Edge := none
  upper? : Option Edge := none
  lower? : Option Edge := none

structure Params extends Parse where
  idx : Expr
  idxProof : Expr
  hints : Std.HashMap Expr Hints := {}

def Params.idxBody (s : Params) := mkApp s.idx (.bvar 0)

def Params.update (s : Params) (x : Expr) (f : Hints → Hints) : Params :=
  { s with hints := s.hints.insert x (f (s.hints.getD x {})) }

def Params.freshness (s : Params) (x : Expr) : MetaM Nat := do
  let .leaf ← view x | return 0
  if x == s.idxBody then return 0
  let mut k := 1
  for fv in (collectFVars {} x).fvarIds do
    k := max k ((← fv.getDecl).index+1)
  return k

def Params.orderHint (s : Params) (lt : Bool) (x y h : Expr) : MetaM Params := do
  let x ← s.head x
  let y ← s.head y
  if x == y then return s
  if (← s.freshness x) < (← s.freshness y) then
    let k := if lt then ``hintSucc else ``hintLE
    return s.update y fun a => { a with lower? := some ⟨x, k, h⟩ }
  let k := if lt then ``hintLT else ``hintLE
  return s.update x fun a => { a with upper? := some ⟨y, k, h⟩ }

def Params.eqHint (s : Params) (x y h : Expr) : MetaM Params := do
  let x ← s.head x
  let y ← s.head y
  if x == y then return s
  if (← s.freshness x) < (← s.freshness y) then
    return s.update y fun a => { a with eq? := some ⟨x, ``hintEqR, h⟩ }
  return s.update x fun a => { a with eq? := some ⟨y, ``hintEq, h⟩ }

/-- Given seq-wise proposition (body with #0) and proof of Holds,
add as hints. -/
partial def Params.hint (s : Params) (p h : Expr) : MetaM Params := withIncRecDepth do
  let p ← s.head p
  if p.isAppOfArity ``And 2 then
    let a := p.appFn!.appArg!
    let b := p.appArg!
    let args := #[bindI a, bindI b, h]
    let s ← s.hint a (app ``hintLeft args)
    return ← s.hint b (app ``hintRight args)
  match ← comparison? p with
  | some (.le, x, y) => s.orderHint false x y h
  | some (.lt, x, y) => s.orderHint true x y h
  | some (.eq, x, y) => s.eqHint x y h
  | _ => return s

def Params.outer (s : Params) (h : Expr) : MetaM Params := do
  let type ← instantiateMVars (← inferType h)
  unless ← isProp type do throwError "expected proof"
  if type.hasExprMVar then throwError "unresolved metavariables"
  if let some p ← eventually? (← s.head type) then
    return ← s.hint (mkApp p s.idxBody) (app ``hintEvent #[s.idx, s.idxProof, p, h])
  s.hint type (app ``hintConst #[type, h])

abbrev EM := StateRefT (Std.HashMap Expr (Option Val)) M

initialize registerTraceClass `grows

def atomName : Nat → String
  | 0 => "γ"
  | 1 => "η"
  | 2 => "n"
  | i => "a" ++ toString i

def monText (x : Mon) : String :=
  String.intercalate "*" (x.vars.map atomName)

def polyText (p : Poly) : String :=
  if p.ts.isEmpty then "0"
  else String.intercalate "+" (p.ts.map fun (a, x) => toString a ++ monText x)

def bText (u : Option Bnd) : String :=
  (u.map (fun b => polyText b.p)).getD "?"

def valText (u : Val) : String :=
  polyText u.c.p ++ " log:[" ++ bText u.lo ++ ", " ++ bText u.up ++ "]" ++
    (if u.dy.isSome then " dy" else "")

partial def eval (s : Params) (e : Expr) : EM Val := withIncRecDepth do
  let e ← s.head e
  if let some x := (← get)[e]? then
    let some v := x | throwError "cycle through atom hints"
    return v
  if (← get).size > 300 then throwError "expression too large for grows"
  modify fun m => m.insert e none
  let v ← match ← view e with
  | .num n =>
    if n.log2 > 256 then throwError "literal too large for grows"
    pure (literal n)
  | .bin f x y =>
    let u ← eval s x
    let v ← eval s y
    f u v
  | .log c x =>
    let u ← eval s x
    logVal c u
  | .leaf =>
    let seq := bindI e
    let fixed := !e.hasLooseBVars
    let h := s.hints.getD e {}
    if let some a := h.eq? then
      let u ← eval s a.other
      pure (sameVal { seq, fixed } u (app a.fn #[seq, u.seq, a.holds]))
    else
      let upper ← h.upper?.mapM fun a => do
        let u ← eval s a.other
        return (u, app a.fn #[seq, u.seq, a.holds])
      let lower ← h.lower?.mapM fun a => do
        let u ← eval s a.other
        let h := app a.fn #[u.seq, seq, a.holds]
        if a.fn == ``hintSucc then return (← addVal u (literal 1), h)
        return (u, h)
      let tighter := do
        let a ← h.upper?
        guard (a.fn == ``hintLT)
        let (u, _) ← upper
        return upperVia (valE seq) (u.c-1) (app ``hintPred #[seq, u.seq, a.holds])
      leafVal seq fixed upper lower tighter
  trace[grows] "{bindI e} ⇒ {valText v}"
  modify fun m => m.insert e (some v)
  return v

def solveLt? (u v : Val) : M (Option Expr) := do
  let w ← addVal u (literal 1)
  return (← w.le? v).map fun h => app ``doneLT #[u.seq, v.seq, h]

def solveEnd (s : Params) (r : Relation) (x y : Expr) : EM Expr := do
  let u ← eval s x
  let v ← eval s y
  match r with
  | .le =>
    if let some h ← u.le? v then return app ``doneLE #[u.seq, v.seq, h]
  | .lt =>
    if let some h ← solveLt? u v then return h
  | .eq =>
    if let some h ← u.le? v then
      if let some k ← v.le? u then return app ``doneEq #[u.seq, v.seq, h, k]
  | .ne =>
    if let some h ← solveLt? u v then return app ``doneNe #[u.seq, v.seq, h]
    if let some h ← solveLt? v u then return app ``doneNe' #[u.seq, v.seq, h]
  | .dvd =>
    if let some h ← dyDvd? u v then return h
  throwError "grows couldn't verify the bound"

/-- Recurse through universal binders; choose bad parameters along
the sequence in case of failure. `p` body with #0. -/
partial def solveBad (s : Params) (p : Expr) : MetaM Expr := withIncRecDepth do
  let head ← s.head p
  if let .forallE name α q bi := head then
    let u ← withLocalDeclD `i natTy fun i => getLevel (α.instantiate1 i)
    let isProof ← withLocalDeclD `i natTy fun i => isProp (α.instantiate1 i)
    return ← withLocalDeclD name (.forallE `i natTy α .default) fun x => do
      let s ← if isProof then s.hint α (app ``hintAll #[bindI α, x]) else pure s
      let pf ← solveBad s (q.instantiate1 (mkApp x (.bvar 0)))
      return mkApp3 (mkConst ``noBad_forall [u]) (bindI α)
        (bindI (.lam name α q bi)) (← mkLambdaFVars #[x] pf)
  let some (r, x, y) ← comparison? head
    | throwError "expected universal binders or Nat comparison"
  let (arena, v) := startArena s.idx (app ``high_index #[s.idx, s.idxProof])
  let pf ← ((solveEnd s r x y).run' ((∅ : Std.HashMap ..).insert s.idxBody (some v))).run' arena
  return app ``finishBad #[bindI p, pf]

def solve (parse : Parse) (goal : Expr) (facts : Array Expr) : MetaM Expr := do
  if goal.hasExprMVar then throwError "unresolved metavariables in goal"
  let some p ← eventually? (← parse.head goal)
    | throwError "expected `∀ᶠ n : ℕ in atTop, ...`"
  let pf ← withLocalDeclD `n (mkConst ``N) fun idx =>
    withLocalDeclD `hn (app ``Index #[idx]) fun hv => do
      let s ← facts.foldlM Params.outer { parse with idx, idxProof := hv }
      mkLambdaFVars #[idx, hv] (← solveBad s (mkApp p s.idxBody))
  return app ``start #[p, pf]

end OAI.Tactic.Langlands.Grows
