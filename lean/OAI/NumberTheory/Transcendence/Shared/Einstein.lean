module

public import OAI.NumberTheory.Transcendence.Shared.Einstein.Matcher

/-!
# The `einstein` tactic

A tactic for equality of two sums of products (tensor contractions) over
a commutative semiring. See also the examples below.

Import privately (`import OAI.NumberTheory.Transcendence.Shared.Einstein`) for use in proofs.

## How to use

1. Get to a scalar goal. E.g. `ext i j` in a matrix identity over ℂ.
2. Expose contraction syntax on both sides, e.g.
   `simp only [Matrix.mul_apply, Matrix.one_apply, ...]`.
3. `einstein`.

Syntax expected (after elaboration in the usual way, in particular using the
type's `CommSemiring` operations):

* `∑ i, ...` or `∑ i ∈ s, ...` (`Finset.sum`, `s` is a finset; index type
  and finset may depend on outer variables),
* `x * y`, `1`,
* `if p then x else 0` (`ite`, not `dite`),
* and arbitrary scalar atoms.

(`x` and `y` above also have contraction syntax.) You'll generally want to
expose the same structure on the two sides. Don't expect automatic unfolding
of definitions; for instance a matrix entry is an atom, even if it reduces to
a sum. The tactic just looks at the syntactic head (`Finset.sum`, `HMul.hMul`
etc.) after a little beta reduction, recursing into operands at compound
expressions. Expects ordinary homogeneous multiplication wherever
`HMul.hMul` is encountered.

## What it does

Try to show the two contractions equal, allowing:

* permuting sums;
* distributing products over sums;
* moving the filters (ifs) around;
* splitting product indices;
* solving for variables with Kronecker deltas (equality filters);
* associativity, commutativity and unit for multiplication.

More precisely, on each side it builds the pattern of valid assignments:
one variable per sum index (including inner sums anywhere in the contraction),
subject to
* membership in specified finsets (unless syntactically `Finset.univ`),
* all the filter conditions.

Variables on product types (`Prod`, recognizing reducible definitions;
`einstein!` looks with default transparency) are recursively split. Also
`PUnit` variables are removed. Conjunctions (`And`, `True`) and equalities
on product types are also split.

Repeatedly use a condition `x = e` or `e = x` to eliminate a variable `x`
when possible: look for a syntactic occurrence as one side of an equality
where the other side doesn't depend on `x`. No backtracking here. There is a
little simplification: e.g. during elimination we reduce beta and `Prod`
projections on pairs. So a typical condition like `p.1 = q.2` on product
indices will work fine, but it helps if it's written as directly as possible.
Remove reflexive equalities.

On success the final Patterns match:

* Some permutation of remaining variables respects types.
* The residual conditions on each side imply those on the other (under
  the permutation).
* The weights (products of all the scalar atoms, after substitutions) agree,
  with the residual conditions on the left assumed.
* The last two checks are by matching conditions and matching weight factors
  by definitional equality (also using `Eq.symm` if needed, AC with unit for
  the weight). Manual mode lets the user supply additional proofs.

This matching suffices for equality, since each contraction equals the sum
of the weight over all solutions of its Pattern (which are finite in number).
The tactic generates a proof using generic lemmas like
`OAI.NumberTheory.Transcendence.Shared.Einstein.certify`.

## When automation fails

Read the two Patterns in the error. If they don't seem to match at all,
perhaps you're not exposing the right syntax (examples: one side reducing
`if`s prematurely, a factor not recognized because under a `let`, a delta
not solving because an index function is hidden; try `dsimp only`).

If the Patterns *should* match, give the permutation manually:

* `einstein [1, 2, 0]` matches left variable 0 with right variable 1,
  left 1 with right 2, left 2 with right 0.
* This also makes it so that if there are conditions not matched, or
  weights not matched, these become subgoals (the type match must still succeed).
  For instance `einstein [0, 2, 1] <;> grind` might finish the proof.

Another thing to try is `einstein!` (or `einstein! [..]`). This uses
stronger transparency when looking for product types and matching terms.
However it also has more risk of timeouts (especially when comparing
non-defeq terms). The regular tactic uses reducible transparency for the
defeq matching and product recognition (though always using default
transparency for some positive checks, e.g. that the multiplication used
is compatible with the `CommSemiring` instance).

Limitations:

* Finding a permutation is heuristic. It uses the syntactic support of a
  term on the variables (and order of first appearance), so if the two
  sides differ in this way it may not find a permutation, even if giving it
  manually would work. See Einstein/Matcher for details.
* The tactic isn't complete for any particular theory. E.g. after solving
  for variables with deltas on each side independently, the patterns might
  differ (even the number of remaining variables). And it doesn't try
  reasoning about the residual conditions (e.g. transitivity); that's what
  manual mode is for. Not designed for showing a contraction is zero
  (`0` is just another atom), not for addition.
* As with most automation, very big goals can lead to large proofs and timeouts;
  defeq checks can sometimes be fragile or slow (including at kernel checking
  time). It can help to write atoms etc. in an explicit consistent normal form.
* Resolve expression metavariables in your target before using.
-/

public meta section

namespace OAI.NumberTheory.Transcendence.Shared.Einstein
open Lean Meta

/-!
Finishing step.

Instantiate `certify`:
* Graph: parameterized by normalized left assignments, with the given
  permutation to right variables.
* Weight equality in that parameterization: the AC proof, or a new goal.
* Forward map satisfying graph predicate: eliminate left worlds, giving
  the same parameterization.
* Backward map: eliminate right worlds and compose with inverse permutation;
  for proof parameters we use proof irrelevance.
* Map computation rules: hold definitionally.
-/

private abbrev SolveM := StateRefT (Array Slot) MetaM

/-- Record a proof obligation quantified over the pattern parameters
and return a term in that parameter context. -/
private def obligation (p : Pattern) (type : Expr) : SolveM Expr := do
  let hyp ← freshSlot `hyp (forallSlots p.slots type) .zero
  modify (·.push hyp)
  return mkAppN hyp.var p.vars

private structure Match where
  args : Array Expr
  point : Expr
  weight : Weight

/-- Translate p slots to an assignment of q slots.
`indices`: where each q-variable goes in p. -/
private def matchSlots (p q : Pattern) (indices : Array Nat) : SolveM Match := do
  let replacements := indices.map (p.vs[·]!)
  let args := replacements.map Slot.var
  let subst := (·.replaceFVars (q.vs.map Slot.var) args)
  withSlots p.vs do
    for x in q.vs, y in replacements do
      let type := subst x.type
      unless ← withDefault (same y.type type) do
        throwError "Bad match: variable {y.var} has type {y.type}, expected {type}"
  let candidates := p.hs.map (fun h => (h.type, h.var)) ++ p.hs.filterMap mirror?
  let props := q.hs.map (subst <| ·.type)
  let matches? ← withSlots p.vs <| props.mapM fun prop => do
    if let some (_, pf) := candidates.find? (·.1 == prop) then return some pf
    let found ← candidates.findM? (fun c => same c.1 prop)
    return found.map Prod.snd
  let mut args := args
  for prop in props, pf? in matches? do
    let pf ← match pf? with
      | some pf => pure pf
      | none => obligation p prop
    args := args.push pf
  return {
    args
    point := q.point.replaceFVars q.vars args
    weight := q.weight.map subst
  }

private def inverse (n : Nat) (perm : Array Nat) : MetaM (Array Nat) := do
  unless perm.size == n do throwError "Expected permutation of size {n}"
  let mut inverse := Array.replicate n n
  for x in perm, i in [:n] do
    unless x < n && inverse[x]! == n do throwError "Not a permutation of [0, {n})"
    inverse := inverse.set! x i
  return inverse

private def certificate (s : Scalars) (l r : Normal) (perm : Array Nat) : SolveM Expr := do
  let p := l.pat
  let q := r.pat
  unless p.vs.size == q.vs.size do
    throwError "Different numbers of pattern variables"
  let backward ← inverse p.vs.size perm
  let fwd ← matchSlots p q backward
  let bwd ← matchSlots q p perm

  let X := l.repr.world
  let Y := r.repr.world
  let v := l.repr.level
  let w := r.repr.level
  let pred ← freshSlot `rel
    (mkForall `x .default X (mkForall `y .default Y (.sort .zero))) (Level.max v w).succ
  -- Let-bind the graph, referenced throughout both eliminators.
  let graphType := mkForall `p .default pred.type (.sort .zero)
  let graph := mkFVar (← mkFreshFVarId)
  let graphValue := lambdaSlots #[pred] <| forallSlots p.slots <|
    mkApp2 pred.var p.point fwd.point
  let all ← freshSlot `all (mkApp graph pred.var) .zero
  let instanceProof := fun args =>
    lambdaSlots #[pred, all] <| mkAppN all.var args
  let app := fun n => mkApp3 (mkConst n [v, w]) X Y graph

  let F := l.elim w.succ (app ``RightPartner) <|
    mkApp3 (app ``RightPartner.mk) p.point fwd.point (instanceProof p.vars)
  let B := r.elim v.succ (app ``LeftPartner) <|
    mkApp3 (app ``LeftPartner.mk) q.point bwd.point (instanceProof bwd.args)
  let lawF := lambdaSlots p.slots <| mkApp2 (mkConst ``Eq.refl [w.succ]) Y fwd.point
  let lawB := lambdaSlots p.slots <| mkApp2 (mkConst ``Eq.refl [v.succ]) X p.point

  let acProof? ← withSlots p.vs <| AC.solve? s p.weight fwd.weight
  let weightProof ← match acProof? with
    | some pf => pure pf
    | none =>
      obligation p <|
        mkApp3 (mkConst ``Eq [s.u.succ]) s.ty (p.weight.expr s) (fwd.weight.expr s)
  let wt := lambdaSlots p.slots weightProof

  let body := mkAppN (s.base ``certify [v, w]) <|
    l.repr.args ++ r.repr.args ++ #[graph, F, B, lawF, lawB, wt]
  return mkLet `graph graphType graphValue (body.abstract #[graph])

private def showPattern (p : Pattern) : MetaM MessageData := withSlots p.vs do
  let lines := (p.vs.zipIdx.map fun (x, i) => m!"{i}: {x.var} : {x.type}") ++
    (p.hs.map fun h => m!"require {h.type}") ++
    #[m!"weight factors: {p.weight.atoms.toList}"]
  addMessageContext <| MessageData.joinSep lines.toList "\n"

/-- Attempt to solve a scalar contraction goal. -/
def run (goal : MVarId) (strong : Bool) (perm? : Option (Array Nat)) : MetaM (List MVarId) :=
    goal.withContext <| withTransparency (if strong then .default else .reducible) do
  goal.checkNotAssigned `einstein
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then throwError "einstein: resolve metavariables in the target first"
  let some (ty, lhs, rhs) := target.consumeMData.eq?
    | throwError "einstein: expected an equality"
  let s ← withDefault (mkScalars ty)
  let l ← normalize s lhs
  let r ← normalize s rhs
  let (pf, hyps) ← try
    let perm ← match perm? with
      | some perm => pure perm
      | none =>
        let some perm ← Permutation.guess l.pat r.pat
          | throwError "Could not find isomorphism"
        pure perm
    let (pf, hyps) ← (certificate s l r perm).run #[]
    if perm?.isNone && !hyps.isEmpty then
      throwError "Could not verify all obligations for permutation {perm.toList}"
    pure (pf, hyps)
  catch ex =>
    throwError "einstein: {ex.toMessageData}\n\
      Left pattern:{indentD (← showPattern l.pat)}\n\
      Right pattern:{indentD (← showPattern r.pat)}\n\
      Manual mode: give [right variable indices in left order] to get remaining proof obligations."
  -- Types of obligations are independent. Bundle them as arguments
  -- so that even large proofs can be supplied without duplication.
  let goals ← hyps.mapM fun h => mkFreshExprSyntheticOpaqueMVar h.type
  let pf := mkAppN (lambdaSlots hyps pf) goals
  unless ← goal.checkedAssign pf do throwError "Could not assign Einstein goal"
  return (goals.map (·.mvarId!)).toList

open Lean.Elab.Tactic

/-- Prove equality of two scalar contractions (commutative semiring).
Expose sums (`Finset.sum`, e.g. `∑ i, ...`), multiplication and Kronecker
deltas/filters (`if p then ... else 0`). Allows permuting sums, distributing,
splitting product indices (`Prod`), solving for indices with equality filters.
Give `[1, 0, ...]` for a manual permutation of remaining variables (also to
get unsolved obligations as goals). See Einstein.lean.
-/
syntax (name := einsteinTac) &"einstein" (" [" num,* "]")? : tactic

/-- Like `einstein`, trying harder to see definitional equalities and product types. -/
syntax (name := einsteinBangTac) &"einstein!" (" [" num,* "]")? : tactic

elab_rules : tactic
  | `(tactic| einstein $[[$perm,*]]?) =>
      liftMetaTactic fun g => run g false (perm.map fun p => p.getElems.map TSyntax.getNat)
  | `(tactic| einstein! $[[$perm,*]]?) =>
      liftMetaTactic fun g => run g true (perm.map fun p => p.getElems.map TSyntax.getNat)

end OAI.NumberTheory.Transcendence.Shared.Einstein

end

/-! ## Examples -/

section
open Classical

variable {R A B : Type*} [CommSemiring R] [Fintype A] [Fintype B]

example (f : A → B → R) (g : B → A → R) :
    (∑ p : A × B, f p.1 p.2 * ∑ q : B × A, g q.1 q.2 *
      if p.1 = q.2 then f q.2 p.2 else 0) =
    ∑ i, (∑ j, g j i) * ∑ j, f i j * f i j := by
  einstein

example (f : A → A → R) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j * f j k * f k l * f l i) =
    ∑ i, ∑ j, (∑ k, f i k * f k j) * ∑ k, f k i * f j k := by
  einstein

example (C : A → Type*) (s : ∀ i, Finset (C i)) (f : ∀ i, C i → R) (a : B → A) :
    (∑ i, ∑ j ∈ s i, f i j * ∑ b, if i = a b then 1 else 0) =
    ∑ b, ∑ j ∈ s (a b), f (a b) j := by
  einstein

example (f : A → B → B → R) (x y z : A) :
    (∑ i, ∑ j, ∑ k, if i = x ∧ i = y ∧ y = z then f i j k else 0) =
    if z = x ∧ z = y then (∑ k, ∑ j, f z j k) else 0 := by
  einstein [1, 0] <;> grind

end
