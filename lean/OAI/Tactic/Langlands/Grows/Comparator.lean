module

public import OAI.Tactic.Langlands.Grows.TacticTheory

/-!
# Polynomial normalization, assembling proofs with the steps of `Theory`

This and subsequent files generally construct proofs by direct
application (`app`) of backend lemmas (not involving universe
parameters). For speed we don't infer types while constructing.
These internal meta functions are only for use in the context of
the tactic (guarded input syntax, size limits, safe coefficients,
arena invariants, expected type, etc.).

The polynomials are sparse lists of terms (nonzero ℤ coefficient,
monomial with sorted variable indices). Each polynomial or monomial
also carries its `Expr` interpretation as a hyperreal in a fixed
shape: list of `cons` or `times`, respectively, ending in `zero`
or `one`. Corresponding variables denote syntactically equal
expressions within a run.
-/

public meta section
open Lean

namespace OAI.Tactic.Langlands.Grows

@[inline] def app (n : Name) (xs : Array Expr) : Expr := mkAppN (mkConst n) xs

def int : Int → Expr
  | .ofNat n => app ``Int.ofNat #[mkRawNatLit n]
  | .negSucc n => app ``Int.negSucc #[mkRawNatLit n]

/-- Sorted monomial. -/
structure Mon where
  vars : List Nat
  e : Expr
  deriving Inhabited

instance : BEq Mon := ⟨fun x y => x.vars == y.vars⟩
instance : Hashable Mon := ⟨fun x => hash x.vars⟩

instance : Ord Mon where
  compare x y := (compare y.vars.length x.vars.length).then (compare x.vars y.vars)

instance : One Mon := ⟨⟨[], mkConst ``one⟩⟩

def Mon.cons (i : Nat) (x : Expr) (t : Mon) : Mon := ⟨i :: t.vars, app ``times #[x, t.e]⟩

def Mon.hd! (x : Mon) : Expr := x.e.appFn!.appArg!
def Mon.tl! (x : Mon) : Mon := ⟨x.vars.tail, x.e.appArg!⟩

/-- Sparse polynomial. Sorted by decreasing degree then lex (a
multiplicative monomial order). -/
structure Poly where
  ts : List (Int × Mon)
  e : Expr
  deriving Inhabited

instance : BEq Poly := ⟨fun x y => x.ts == y.ts⟩
instance : Hashable Poly := ⟨fun x => hash x.ts⟩

instance : Zero Poly := ⟨⟨[], mkConst ``zero⟩⟩

def Poly.push (a : Int) (x : Mon) (p : Poly) : Poly :=
  ⟨(a, x) :: p.ts, app ``cons #[int a, x.e, p.e]⟩

def Poly.tail! (p : Poly) : Poly := ⟨p.ts.tail, p.e.appArg!⟩

def Poly.monomial (a : Int) (x : Mon) : Poly := if a == 0 then 0 else .push a x 0
def Poly.const (a : Int) : Poly := .monomial a 1

instance : One Poly := ⟨.const 1⟩

/-- Merge factors. Returns normalized product and proof. -/
partial def Mon.mul (p q : Mon) : Mon × Expr :=
  match p.vars, q.vars with
  | [], _ => (q, app ``mul1L #[q.e])
  | _, [] => (p, app ``mul1R #[p.e])
  | i :: _, j :: _ =>
    if i ≤ j then
      let x := p.hd!
      let p := p.tl!
      let (r, h) := p.mul q
      (.cons i x r, app ``mulL #[x, p.e, q.e, r.e, h])
    else
      let x := q.hd!
      let q := q.tl!
      let (r, h) := p.mul q
      (.cons j x r, app ``mulR #[x, p.e, q.e, r.e, h])

namespace Poly

/-- Merge terms. Returns normalized sum and proof. -/
partial def add (p q : Poly) : Poly × Expr :=
  match p.ts, q.ts with
  | [], _ => (q, app ``add0L #[q.e])
  | _, [] => (p, app ``add0R #[p.e])
  | (a, x) :: _, (b, y) :: _ =>
    match compare x y with
    | .lt =>
      let p := p.tail!
      let (r, h) := p.add q
      (push a x r, app ``addL #[int a, x.e, p.e, q.e, r.e, h])
    | .gt =>
      let q := q.tail!
      let (r, h) := p.add q
      (push b y r, app ``addR #[int b, y.e, p.e, q.e, r.e, h])
    | .eq =>
      let p := p.tail!
      let q := q.tail!
      let (r, h) := p.add q
      if a+b == 0 then
        (r, app ``addCancel #[int a, x.e, p.e, q.e, r.e, h])
      else
        (push (a+b) x r, app ``addBoth #[int a, int b, x.e, p.e, q.e, r.e, h])

partial def neg (p : Poly) : Poly × Expr :=
  match p.ts with
  | [] => (0, mkConst ``negZ)
  | (a, x) :: _ =>
    let p := p.tail!
    let (q, h) := p.neg
    (push (-a) x q, app ``negC #[int a, x.e, p.e, q.e, h])

def sub (p q : Poly) : Poly × Expr :=
  let (r, h) := q.neg
  let (s, k) := p.add r
  (s, app ``subStep #[p.e, q.e, r.e, s.e, h, k])

/-- Scale by nonzero coefficient times a monomial. -/
partial def scale (a : Int) (x : Mon) (p : Poly) : Poly × Expr :=
  match p.ts with
  | [] => (0, app ``scale0 #[int a, x.e])
  | (b, y) :: _ =>
    let p := p.tail!
    let (z, h) := x.mul y
    let (q, k) := scale a x p
    (push (a*b) z q, app ``scaleC #[int a, int b, x.e, y.e, z.e, p.e, q.e, h, k])

/-- For small polynomials only. -/
partial def mul (p q : Poly) : Poly × Expr :=
  match p.ts, q.ts with
  | [], _ => (0, app ``mul0L #[q.e])
  | _, [] => (0, app ``mul0R #[p.e])
  | (a, x) :: _, _ =>
    let p := p.tail!
    let (u, h) := scale a x q
    let (v, k) := p.mul q
    let (w, l) := u.add v
    (w, app ``mulC #[int a, x.e, p.e, q.e, u.e, v.e, w.e, h, k, l])

def size (p : Poly) := p.ts.length

def degree (p : Poly) := match p.ts with
  | [] => 0
  | (_, x) :: _ => x.vars.length

def big (p : Poly) : Bool :=
  p.size > 24 || p.degree > 24 || p.ts.any fun (a, _) => a.natAbs.log2 ≥ 512

/-- Positive part coefficientwise. -/
def pos (p : Poly) := p.ts.foldr (fun (a, x) r => if 0 < a then push a x r else r) 0

def join (p q : Poly) : Poly := (p.add (q.sub p).1.pos).1

end Poly
end OAI.Tactic.Langlands.Grows

/-!
## Recursive polynomial exponent comparator for EF-scale inequalities

Atoms are known nonnegative. They come with exponents as in `TacticTheory`.
Soft exponent metadata is triangular in atom index, so that recursing
on exponent comparisons can terminate. Atom 0 is γ itself.

To prove a sparse polynomial nonnegative (or positive with Gap):

* try showing every negative term's monomial is strongly dominated by
  some positive term's monomial. For Gap, also find a positive term
  with Gap.
* failing that, try substituting an affine upper/lower bound available
  for some atom, in the appropriate direction.
* or replace a monomial by another based on the strong exponent bounds
  (when differing just by a small constant).

The exponent-recursive comparisons strictly decrease max non-terminal
atom index. The terminal case is non-recursive or reduces to the sign
of zero. For substitution/ratio rewrites, the multiset of monomials
(strict order on individual monomials: compare degrees starting with
highest atom index) strictly decreases.

Heuristic; small polynomials only.
-/

namespace OAI.Tactic.Langlands.Grows

/-- Proof w.r.t. polynomial, type depends on field this is used in. -/
structure Bnd where
  p : Poly
  h : Expr
  deriving Inhabited

/-- Distinguished scale. -/
structure RefScale where
  g : Expr
  hg : Expr
  deriving Inhabited

def RefScale.softUp (s : RefScale) (x : Expr) (b : Bnd) : Bnd :=
  ⟨b.p, app ``soft_up #[x, s.g, b.p.e, s.hg, b.h]⟩

def RefScale.softLo (s : RefScale) (x : Expr) (b : Bnd) : Bnd :=
  ⟨b.p, app ``soft_lo #[x, s.g, b.p.e, s.hg, b.h]⟩

def mulUp (x y nnY : Expr) (a b : Bnd) : Bnd :=
  let (r, e) := a.p.add b.p
  ⟨r, app ``combineUp #[x, y, a.p.e, b.p.e, r.e, a.h, b.h, e, nnY]⟩

def mulLo (x y : Expr) (a b : Bnd) : Bnd :=
  let (r, e) := a.p.add b.p
  ⟨r, app ``combineLo #[x, y, a.p.e, b.p.e, r.e, a.h, b.h, e]⟩

/-- Known bounds/properties of nonnegative `x` (atom or monomial).
Proof types indicated (`p` is the polynomial in the associated
`Bnd`). We use the weak exponent bounds in `dom_soft`, allowing
exponent recursion to terminate. -/
structure ScaleInfo where
  x : Expr
  nn : Expr
  up : Option Bnd := none /- Up x p -/
  lo : Option Bnd := none /- Lo x p -/
  weakUp : Option Bnd := none /- SoftUp g x p -/
  weakLo : Option Bnd := none /- SoftLo g x p -/
  small : Option Expr := none
  deriving Inhabited

def oneInfo (s : RefScale) : ScaleInfo :=
  let up := ⟨0, mkConst ``oneUp⟩
  let lo := ⟨0, mkConst ``oneLo⟩
  let x := mkConst ``one
  ⟨x, mkConst ``nn_one, some up, some lo, some (s.softUp x up), some (s.softLo x lo),
    some (mkConst ``small_one)⟩

def mulInfo (s : RefScale) (u v : ScaleInfo) : ScaleInfo := Id.run do
  let x := u.x
  let y := v.x
  let fit (b : Bnd) := !b.p.big
  return {
    x := app ``times #[x, y]
    nn := app ``nn_mul #[x, y, u.nn, v.nn]
    small := do return app ``small_mul #[x, y, ←u.small, ←v.small, u.nn, v.nn]
    up := (mulUp x y v.nn <$> u.up <*> v.up).filter fit
    lo := (mulLo x y <$> u.lo <*> v.lo).filter fit
    weakUp := (do
      let a ← u.weakUp
      let b ← v.weakUp
      let (r, e) := a.p.add b.p
      return Bnd.mk r (app ``combineSoftUp #[s.g, x, y, a.p.e, b.p.e, r.e, a.h, b.h, e, v.nn])).filter fit
    weakLo := (do
      let a ← u.weakLo
      let b ← v.weakLo
      let (r, e) := a.p.add b.p
      return Bnd.mk r (app ``combineSoftLo #[s.g, x, y, a.p.e, b.p.e, r.e, a.h, b.h, e])).filter fit
  }

/-- An atomic variable usable in polynomials.

* Atom 0 is γ itself; weak exponents zero.
* Strong exponent bounds if available; can involve γ
  (even for γ itself).
* Soft exponents, referencing only earlier atoms.
* Optionally, direct polynomial bounds (`lower`, `upper`) in
  earlier atoms. For instance, from inequality hypotheses.
-/
structure AtomInfo extends ScaleInfo where
  lower : Option Bnd := none /- p ≤ x -/
  upper : Option Bnd := none /- x ≤ p -/
  deriving Inhabited

/- Polynomial p nonnegative; possibly also Gap -/
structure SignProof where
  nn : Expr
  gap : Option Expr
  deriving Inhabited

structure Arena extends RefScale where
  atoms : Array AtomInfo := #[]
  monCache : Std.HashMap Mon ScaleInfo := {}
  signCache : Std.HashMap Poly (Option SignProof) := {}
  ratioUses : Nat := 0
  domCache : Std.HashMap (Mon × Mon) (Option Expr) := {}
  deriving Inhabited

-- Use MetaM to compose with later frontend cache transformer
abbrev M := StateRefT Arena MetaM

def refScale : M RefScale := return (← get).toRefScale

def addAtom (a : AtomInfo) : M Nat :=
  modifyGet fun s => (s.atoms.size, { s with atoms := s.atoms.push a })

def atom (i : Nat) : M AtomInfo := return (← get).atoms[i]!

partial def monInfo (x : Mon) : M ScaleInfo := do
  if let some a := (← get).monCache[x]? then return a
  let a ← match x.vars with
  | [] => pure (oneInfo (← refScale))
  | i :: _ => pure (mulInfo (← refScale) (← atom i).toScaleInfo (← monInfo x.tl!))
  modify fun s => { s with monCache := s.monCache.insert x a }
  return a

def mkMon (ids : List Nat) : M Mon := ids.foldrM (fun i t => return .cons i (← atom i).x t) 1

def leRefl (x : Expr) := app ``le_refl' #[x]
def leTrans (x y z h k : Expr) := app ``le_step #[x, y, z, h, k]

def predLit (a : Int) := mkRawNatLit (a.natAbs-1)

/-- All coefficients positive. Given p ≤ b, return 0 ≤ p and for
each monomial x, x ≤ b. -/
partial def parts (p : Poly) (b h : Expr) : M (Expr × List (Mon × Expr)) := do
  let (a, x) :: _ := p.ts | return (mkConst ``nn_zero, [])
  let t := p.tail!
  let nn := (← monInfo x).nn
  let step := app ``part_tail #[predLit a, x.e, t.e, nn]
  let (k, xs) ← parts t b (leTrans t.e p.e b step h)
  let hd := app ``part_head #[predLit a, x.e, t.e, nn, k]
  return (leTrans (mkConst ``zero) t.e p.e k step, (x, leTrans x.e p.e b hd h) :: xs)

/-- Substitute for affine bound on atom i in polynomial.
One occurrence per monomial, where applicable. -/
partial def substitute (i : Nat) (p : Poly) : M (Option Bnd) := do
  let (a, x) :: _ := p.ts | return some ⟨p, leRefl p.e⟩
  let t := p.tail!
  let some q ← substitute i t | return none
  let pos := decide (0 < a)
  let v ← atom i
  if x.vars.contains i then
    if let some w := if pos then v.lower else v.upper then
      let r ← mkMon (x.vars.erase i)
      let factor := app ``factor_cert #[r.e, v.x, x.e, (r.mul (.cons i v.x 1)).2]
      let (s, e) := Poly.scale a r w.p
      let (u, f) := s.add q.p
      if u.big then return none
      return some ⟨u, app (if pos then ``replace_pos else ``replace_neg)
        #[predLit a, x.e, r.e, v.x, w.p.e, t.e, q.p.e, s.e, u.e,
          factor, (← monInfo r).nn, w.h, q.h, e, f]⟩
  let (u, f) := (Poly.push a x 0).add q.p
  if u.big then return none
  return some ⟨u, app ``replace_no #[int a, x.e, t.e, q.p.e, u.e, q.h, f]⟩

def pickSubst? (p : Poly) : M (Option Nat) := do
  let mut r := none
  for (a, x) in p.ts do
    for i in x.vars do
      let v ← atom i
      if (if a > 0 then v.lower else v.upper).isSome then
        r := some (max i (r.getD i))
  return r

partial def deficit (p q : Poly) (b nn : Expr) (hs : List Expr) : Expr :=
  match p.ts with
  | [] => app ``deficit_base #[b, nn]
  | (a, x) :: _ =>
    let p := p.tail!
    if a > 0 then
      let q := q.tail!
      app ``deficit_pos #[int a, x.e, p.e, q.e, b, deficit p q b nn hs]
    else
      app ``deficit_neg #[predLit a, x.e, p.e, q.e, b, hs.head!, deficit p q b nn hs.tail]

/-- After removing common factors, look for strong exponent
bounds that differ just by a small constant k=i-j. Then
2^i x ≤ 2^j y. -/
def ratioSimple? (x y : Mon) : M (Option (Nat × Nat × Expr)) := do
  let some u := (← monInfo x).up | return none
  let some v := (← monInfo y).lo | return none
  let (r, e) := v.p.sub u.p
  let (i, j, d) ← if r.ts.isEmpty then
      pure (0, 0, app ``ratio_zero #[u.p.e, v.p.e, e])
    else
      let [(k, w)] := r.ts | return none
      if !w.vars.isEmpty || k.natAbs > 256 then return none
      let i := k.toNat
      let j := (-k).toNat
      pure (i, j, app ``ratio_const #[mkRawNatLit i, mkRawNatLit j, u.p.e, v.p.e, e])
  return some (i, j, app ``ratio_cert
    #[mkRawNatLit i, mkRawNatLit j, x.e, y.e, u.p.e, v.p.e, u.h, v.h, d])

def ratio? (x y : Mon) : M (Option (Nat × Nat × Expr)) := do
  let rv := x.vars.diff y.vars
  if rv == x.vars then return ← ratioSimple? x y
  let r ← mkMon rv
  let s ← mkMon (y.vars.diff x.vars)
  let some (i, j, h) ← ratioSimple? r s | return none
  let t ← mkMon (x.vars.diff rv)
  return some (i, j, app ``ratio_cancel #[mkRawNatLit i, mkRawNatLit j, x.e, y.e, r.e, s.e, t.e,
    (t.mul r).2, (t.mul s).2, (← monInfo t).nn, h])

def ratioRewrite? (p : Poly) (a : Nat) (x : Mon) : M (Option (Nat × Poly × Expr)) := do
  for (b, y) in p.ts do
    if b ≤ 0 then continue
    let some (i, j, h) ← ratio? x y | continue
    let (r, er) := Poly.scale (2^i) 1 p
    let (s, es) := r.add (.push (a*2^i) x 0)
    let (q, eq) := s.add (.push (-(a*2^j)) y 0)
    if q.big then continue
    return some (i, q, app ``ratio_change #[mkRawNatLit i, mkRawNatLit j, mkRawNatLit a,
      p.e, x.e, y.e, r.e, s.e, q.e, h, er, es, eq])
  return none

mutual
partial def sign? (p : Poly) : M (Option SignProof) := do
  if let some a := (← get).signCache[p]? then return a
  let a ← withIncRecDepth do
    Core.checkSystem "grows"
    signCore p
  modify fun s => { s with signCache := s.signCache.insert p a }
  return a

partial def signCore (p : Poly) : M (Option SignProof) := do
  if p.ts.isEmpty then return some ⟨mkConst ``nn_zero, none⟩
  let g := (← refScale).g
  let b := p.pos
  let (nn, xs) ← parts b b.e (leRefl b.e)
  match ← negatives? p xs b.e with
  | .ok hs =>
    let h := deficit p b b.e nn hs
    let nn := app ``deficit_nn #[p.e, b.e, h]
    for (x, le) in xs do
      if let some k ← monGap? x then
        let k := app ``gap_step #[g, x.e, b.e, k, le]
        return some ⟨nn, some (app ``deficit_gap #[g, p.e, b.e, h, k])⟩
    return some ⟨nn, none⟩
  | .error (a, x) =>
    let k ← viaSubst? p
    if (k.bind (·.gap)).isSome || (← get).ratioUses ≥ 80 then return k
    let some (i, q, h) ← ratioRewrite? p a x | return k
    modify fun s => { s with ratioUses := s.ratioUses+1 }
    let some u ← sign? q | return k
    let e := mkRawNatLit i
    return some ⟨app ``ratio_nn #[e, p.e, q.e, h, u.nn],
      u.gap.map (fun d => app ``ratio_gap #[e, g, p.e, q.e, h, d])⟩

partial def viaSubst? (p : Poly) : M (Option SignProof) := do
  let g := (← refScale).g
  let some i ← pickSubst? p | return none
  let some t ← substitute i p | return none
  let some k ← sign? t.p | return none
  return some ⟨leTrans (mkConst ``zero) t.p.e p.e k.nn t.h,
    k.gap.map (fun h => app ``gap_step #[g, t.p.e, p.e, h, t.h])⟩

partial def negatives? (p : Poly) (xs : List (Mon × Expr)) (b : Expr) :
    M (Except (Nat × Mon) (List Expr)) := do
  let mut hs := []
  for (a, x) in p.ts do
    if a < 0 then
      let mut step := none
      for (y, le) in xs do
        if let some h ← dominates? x y then
          step := some (app ``dom_step #[x.e, y.e, b, h, le])
          break
      let some h := step | return .error (a.natAbs, x)
      hs := h::hs
  return .ok hs.reverse

partial def monGap? (x : Mon) : M (Option Expr) := do
  let s ← refScale
  if x.vars == [0] then return some (app ``gap_terminal #[s.g, s.hg])
  let some b := (← monInfo x).weakLo | return none
  let some h := (← sign? b.p).bind (·.gap) | return none
  return some (app ``gap_monom #[s.g, x.e, b.p.e, s.hg, b.h, h])

partial def dominates? (x y : Mon) : M (Option Expr) := do
  if let some h := (← get).domCache[(x, y)]? then return h
  let h ← domCore x y
  modify fun s => { s with domCache := s.domCache.insert (x, y) h }
  return h

partial def domCore (x y : Mon) : M (Option Expr) := do
  -- remove common factors (by multiset)
  let rv := x.vars.diff y.vars
  if rv != x.vars then
    let wv := y.vars.diff x.vars
    let r ← mkMon rv
    let s ← mkMon wv
    let some h ← dominates? r s | return none
    let t ← mkMon (x.vars.diff rv)
    return some (app ``dcancel #[x.e, y.e, r.e, s.e, t.e,
      (t.mul r).2, (t.mul s).2, (← monInfo t).nn, h])
  let s ← refScale
  let u ← monInfo x
  if y.vars == [0] then
    if let some sm := u.small then
      return some (app ``dom_terminal #[s.g, x.e, s.hg, sm])
    return none
  let some a := u.weakUp | return none
  let some b := (← monInfo y).weakLo | return none
  let (r, e) := b.p.sub a.p
  let some h := (← sign? r).bind (·.gap) | return none
  let h := app ``sub_gap #[s.g, a.p.e, b.p.e, r.e, e, h]
  return some (app ``dom_soft #[x.e, y.e, s.g, a.p.e, b.p.e, s.hg, a.h, b.h, h])
end

def nonneg? (p : Poly) : M (Option Expr) :=
  return (← sign? p).map (·.nn)

def polyLe? (p q : Poly) : M (Option Expr) := do
  if p == q then return some (leRefl p.e)
  let (r, e) := q.sub p
  let some h ← nonneg? r | return none
  return some (app ``sub_nn #[p.e, q.e, r.e, e, h])

def polyMax? (p q : Poly) : M (Option (Poly × Expr × Expr)) := do
  if let some h ← polyLe? q p then return some (p, leRefl p.e, h)
  if let some h ← polyLe? p q then return some (q, h, leRefl q.e)
  let r := p.join q
  if r.big then return none
  let some h ← polyLe? p r | return none
  let some k ← polyLe? q r | return none
  return some (r, h, k)

end OAI.Tactic.Langlands.Grows
