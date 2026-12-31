module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Read

/-!
# Waterfall for pulse estimates

Used for finite numeric estimates in the pulse construction of P7.
In particular we have to budget a *whole recursion* for lifting from
order roughly √k to k. We use explicit estimates working at every node.
The scale parameters satisfy strong hierarchies, but we also have to
hit the right coefficient at certain terms.

The tactic `waterfall` is for **this pattern** of estimates: sparse
Laurent polynomials on a triangular domain, with large slack except
for exact bookkeeping.

## Example

```lean
example (r x y : ℝ) (hr : 100 ≤ r)
    (hx : r^4 ≤ x) (hy : x^2 - 2*x ≤ y ∧ y ≤ x^2) :
    y*(1/r - 4/x) + x ≤ x^2*(1/r - 1/x) := by
  waterfall [hr, hx, hy]
```

## Method

Each atom can have endpoints given by expressions in earlier
atoms. Usually atoms are nonnegative, and endpoints (when present)
too. We test a polynomial for nonnegativity (`Tint` blue) or
nonpositivity (red), recording strictness too when available.

Work in the last variable x. Suppose at least two powers of x occur.
**Drop the leading power onto the next one**, like
```
a x^i + b x^j + … → (a l^(i−j) + b) x^j + …
```
taking l the lower endpoint if a has the same color we're trying
to prove, the upper if opposite. Analyze a recursively; if needed
use *both* reductions (then no need to know a's sign).
Recurse on the result to prove the original color.

With just one power, use the color of its coefficient.
Negative powers are fine (atom required positive). In dropping power 1
to 0 there's no need for x (or endpoints) to be nonnegative.

Details:
* Exploit obvious colors (all monomials the same color).
* There's an alternative way to justify using a positive lower
  substitution: the tail (all but the leading term in x) has the
  opposite color to target. Then the term financing that tail
  at substitution must itself have target color, and at x it
  still covers the tail. Use when the tail has that color obviously.
* Sometimes replace the power of the lower endpoint by zero or a
  smaller power (especially to avoid giant literals; we cap the exponent at a
  scalar lower bound bigger than 1, potentially even at 0 with
  already-large coefficient).

Incomplete. E.g., not aiming to prove squares nonnegative, or even
to use vanishing of variables forced by inequalities. Strictness
can be lost (e.g. if x+y obviously nonnegative from two nonnegative
atoms, we won't use y ≥ 1-x to find strict positivity). Doesn't
optimize order of variables. Elimination can still be expensive:
designed for small estimates with few terms. Avoid generating large
coefficients or powers of non-monomials even in endpoint substitutions.

## Usage

* Goals and facts: comparisons (`≤`, `<`, `=`, etc.) of reals or naturals.
  Can use conjunctions, e.g. by packing common assumptions.
  Atoms recognized in order of first appearance, facts before goal.
  (For `≥` or `>`, first rewrite backwards.)
* Each comparison fact relates a **single atom** to an expression
  in strictly earlier atoms. If an equality is given for that atom,
  use it for direct substitution; otherwise, inequalities give
  endpoints (weak; also use lower bounds, including strict ones, to
  infer that an atom is nonnegative or positive).
  Last bound on each side wins.
* Use standard syntax and canonical types/instances as in estimates
  here:
  - ordinary homogeneous `+`, `*`, literals, power by literal
    natural; cast from ℕ to ℝ.
  - on ℝ also `-`, division and inverse. Use **monomial** denominators,
    all their atoms known positive.
  - Reducible definitions/local lets and those definitions listed in
    the optional unfold clause can also be unfolded for recognition.
    For recognizing comparisons/conjunctions, also tries to force unfolding.
  - Remaining expressions are atoms; we try to match them by
    definitional equality (limited by head and reducibility).
    Nat atoms come with nonnegativity.
* It's a local tool, not a general tactic; in particular, not
  hardened re. syntax/instances, pathological defeq or terms paying
  huge computation (such as giant powers of naturals), metavariables,
  etc. Constructs proof expressions directly from rules
  (`Rules.lean`); as usual, proofs finally checked by
  Lean's kernel.
-/

meta section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall

open Lean Meta

/-! ## Normalize -/

def negate (e : Expr) (a : Out) : M Out := do
  let ⟨q, hq⟩ ← mul (.const (-1)) a.p
  return ⟨q, useThm ``read_neg #[e, a.p.v, q.v, a.pf, hq]⟩

def invert (e : Expr) (a : Out) : M Out := do
  let ⟨q, hq⟩ ← inv a.p
  return ⟨q, useThm ``read_inv #[e, a.p.v, q.v, a.pf, hq]⟩

def binary (thm : Name) (op : Poly → Poly → M Out) (x y : Expr) (a b : Out) : M Out := do
  let ⟨q, hq⟩ ← op a.p b.p
  return ⟨q, useThm thm #[x, y, a.p.v, b.p.v, q.v, a.pf, b.pf, hq]⟩

def subtract (x y : Expr) (a b : Out) : M Out := do
  binary ``read_sub add x y a (← negate y b)

def numeral (n : Nat) (nat : Bool) : M Out := do
  if n.log2 ≥ 64000 then throwError "waterfall numeral too large"
  if !nat then
    if n == 0 then return ⟨0, mkConst ``read_zero⟩
    if n == 1 then return ⟨1, mkConst ``read_one⟩
  return ⟨.const n, useThm ``read_nat #[mkNatLit n, mkIntLit n, intRefl n]⟩

partial def normalize (v : Val) : M Out := do
  if let some r := (← get).norms[v.e]? then return r
  let r ← withIncRecDepth (step v)
  modify fun s => { s with norms := s.norms.insert v.e r }
  return r
where
  step (v : Val) := do
    let arg i := normalize v.args[i]!
    let e i := v.args[i]!.e
    match v.op with
    | .atom =>
      let idx := v.deps.log2
      if let some r := (← box idx).rewrite? then return r
      let x := (← box idx).x
      return ⟨Poly.raw x idx 1 1 0, useThm ``read_atom #[x]⟩
    | .lit n => numeral n v.nat
    | .cast => arg 0
    | .neg => negate (e 0) (← arg 0)
    | .inv => invert (e 0) (← arg 0)
    | .sub => subtract (e 0) (e 1) (← arg 0) (← arg 1)
    | .add =>
      binary (if v.nat then ``read_nadd else ``read_add) add
        (e 0) (e 1) (← arg 0) (← arg 1)
    | .mul =>
      binary (if v.nat then ``read_nmul else ``read_mul) mul
        (e 0) (e 1) (← arg 0) (← arg 1)
    | .div => binary ``read_div mul (e 0) (e 1) (← arg 0) (← invert (e 1) (← arg 1))
    | .pow n =>
      checkExponent n
      let ⟨p, hp⟩ ← arg 0
      let ⟨q, hq⟩ ← pow p n
      return ⟨q, useThm (if v.nat then ``read_npow else ``read_pow)
        #[e 0, mkNatLit n, p.v, q.v, hp, hq]⟩

def closeDeps (specs : Array Spec) (initial : Nat) : Nat := Id.run do
  let mut mask := initial
  for k in [:specs.size] do
    let i := specs.size-1-k
    if mask.testBit i then
      if let some (v, _) := specs[i]!.eq then
        mask := mask ||| v.deps
        continue
      for l in specs[i]!.lo do
        mask := mask ||| l.endpoint.deps
      if let some h := specs[i]!.hi then
        mask := mask ||| h.endpoint.deps
  return mask

def prepareBox (s : Spec) (active : Bool) : M Box := do
  let x := s.real
  if !active then return { x }
  if let some (v, h) := s.eq then
    let ⟨p, hp⟩ ← normalize v
    return { x, rewrite? := some ⟨p, useThm ``rewrite_atom #[x, v.real, p.v, h, hp]⟩ }
  let mut b : Box := { x }
  if s.nat then
    b := { b with nn := some (useThm ``nat_nonneg #[s.e]) }
  -- Normalize endpoints using boxes already built for earlier variables.
  if let some h := s.hi then
    let ⟨p, hp⟩ ← normalize h.endpoint
    b := { b with hi := some ⟨p, useThm ``read_upper #[x, h.endpoint.real, p.v, h.le, hp]⟩ }
  -- Certify nonnegativity (of lower bound, and of atom) and positivity when possible.
  for l in s.lo do
    let ⟨p, hp⟩ ← normalize l.endpoint
    let le := useThm ``read_lower #[x, l.endpoint.real, p.v, l.le, hp]
    let first := b.lo.isNone
    if first then b := { b with lo := some ⟨p, le⟩ }
    if let .ok c ← query p true then
      let nn := useThm ``nonneg #[toExpr c.strict, p.v, c.pf]
      if first then b := { b with loNN := some nn }
      if b.nn.isNone then
        b := { b with nn := some (useThm ``atom_nonneg #[x, p.v, le, nn]) }
      if c.strict then
        if first then b := { b with loPos := some (useThm ``tinted_pos #[p.v, c.pf]) }
        return { b with pos := some (useThm ``atom_pos #[x, p.v, le, c.pf]) }
      if let some h := l.lt then
        let lt := useThm ``read_strict #[x, l.endpoint.real, p.v, h, hp]
        return { b with pos := some (useThm ``atom_strict #[x, p.v, lt, nn]) }
  return b

def prepare (specs : Array Spec) (goal : Goal) : M Unit := do
  let mask := closeDeps specs goal.deps
  for i in [:specs.size] do
    let b ← prepareBox specs[i]! (mask.testBit i)
    modify fun s => { s with boxes := s.boxes.push b }

/-! ## Goal assembly and diagnostics -/

def showNat (n : Nat) : String :=
  if n.log2 < 64 then toString n else s!"~2^{n.log2}"

def showRat (q : Rat) : String :=
  let a := (if q < 0 then "-" else "") ++ showNat q.num.natAbs
  if q.den == 1 then a else a ++ "/" ++ showNat q.den

partial def showPoly (p : Poly) (limit : Nat := 180) : String := go p false ""
where
  go (p : Poly) (parens : Bool) (s : String) : String :=
    if s.length >= limit then if s.endsWith "…" then s else s ++ "…"
    else match p with
      | .const q => s ++ showRat q
      | .node _ _ idx i a r =>
        let wrap := parens && !r.isZero
        let s := if wrap then s ++ "(" else s
        let s :=
          if i == 0 then go a false s
          else
            let t := s ++ "x" ++ toString idx ++ (if i == 1 then "" else "^" ++ toString i)
            if a.isOne then t else go a true (t ++ "*")
        let s := if r.isZero then s else go r false (s ++ " + ")
        if wrap then s ++ ")" else s

def reportBoxes : M Unit := do
  let mut lines := #[]
  for b in (← get).boxes, i in [:(← get).boxes.size] do
    let mark := if b.pos.isSome then "+" else if b.nn.isSome then "0" else "?"
    let mark := if b.rewrite?.isSome then "=" else mark
    lines := lines.push m!"x{i} {mark} {b.x}"
  logInfo (MessageData.joinSep lines.toList "\n")

def need (verbose : Bool) (p : Poly) (dir : Bool) : M Cert := do
  match ← query p dir with
  | .ok c => return c
  | .error t =>
    if !verbose then throwError "waterfall got stuck ({t.msg}); use waterfall +report for details"
    let color := if dir then "nonnegative" else "nonpositive"
    let lines := t.trail.map fun (q, s) => showPoly q ++ "   → " ++ s
    throwError "waterfall trying {color}\n{String.intercalate "\n" lines}\n{t.msg}"

def solve (verbose : Bool) : Goal → M Expr
  | .pair p q l r => do
    return useThm ``And.intro #[p, q, ← solve verbose l, ← solve verbose r]
  | .cmp op a b => do
    let x := a.real
    let y := b.real
    let ⟨p, hp⟩ ← subtract y x (← normalize b) (← normalize a)
    let c ← need verbose p true
    let t := toExpr c.strict
    let down n pf := if a.nat then useThm n #[a.e, b.e, pf] else pf
    match op with
    | .le => return down ``down_le (useThm ``done_le #[x, y, p.v, t, hp, c.pf])
    | .lt =>
      if !c.strict then throwError "waterfall only found non-strict"
      return down ``down_lt (useThm ``done_lt #[x, y, p.v, hp, c.pf])
    | .eq =>
      let d ← need verbose p false
      return down ``down_eq (useThm ``done_eq #[x, y, p.v, t, toExpr d.strict, hp, c.pf, d.pf])

def run (defs : NameSet) (hs : Array Expr) (g : Expr) (verbose : Bool) : MetaM Expr := do
  let (goal, specs) ← readProblem defs hs g
  let work : M Expr := do
    prepare specs goal
    if verbose then reportBoxes
    solve verbose goal
  work.run' {}

open Lean.Elab Tactic

public section

/--
`waterfall [facts] unfold [defs]` tries to prove a real or natural
comparison by Horner reductions on a triangular domain. Use canonical
types and operations. Include facts **in order**; each should bound
the most recent atom in it above or below by an expression in earlier
atoms. Conjunctions OK. `unfold` clause optional. Use
`waterfall +report ...` to see atoms and a possible obstacle on failure.
-/
syntax (name := waterfall)
  &"waterfall" (ppSpace "+" &"report")? ppSpace "[" term,* "]"
  (colGt ppSpace "unfold " "[" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| waterfall $[+report%$r]? [$hs,*] $[unfold [$ds,*]]?) => withMainContext do
    let goal ← getMainGoal
    let mut defs : NameSet := {}
    if let some ds := ds then
      for d in ds.getElems do
        defs := defs.insert (← realizeGlobalConstNoOverloadWithInfo d)
    let args ← hs.getElems.mapM (elabTerm · none)
    let pf ← Waterfall.run defs args (← goal.getType) r.isSome
    goal.checkNotAssigned `waterfall
    unless goal == (← getMainGoal) do throwError "waterfall main goal changed"
    goal.assign pf
    replaceMainGoal []

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall
