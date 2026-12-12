module

public import OAI.NumberTheory.Transcendence.Shared.Einstein.Normal

/-!
# Match normalized contractions

* Find a permutation of remaining variables via hypergraph isomorphism.
  This is only a heuristic: uses syntax as well as definitional equality.
* Given a renaming, try to match weight factors by a permutation;
  emit a proof of the resulting AC identity.
-/

public meta section

namespace OAI.NumberTheory.Transcendence.Shared.Einstein
open Lean Meta

/-- Symmetric version of an equality hypothesis, if applicable. -/
def mirror? (h : Slot) : Option (Expr × Expr) := do
  let (type, a, b) ← h.type.eq?
  let eq := h.type.getAppFn
  return (
    mkApp3 eq type b a,
    mkApp4 (mkConst ``Eq.symm eq.constLevels!) type a b h.var)

namespace Permutation

/-!
Each atomic weight factor gives a hyperedge on the variable vertices. The
edge records slots for the distinct variables mentioned (closed under type
dependencies), in order of appearance after some normalization; the label
is the expression lambda-abstracted over them.

We do this also for each residual predicate (both orientations for
equalities; ignore edge multiplicity here), and the variables themselves
(capturing their types).
-/

private inductive Kind
  | factor
  | predicate
  | variableEdge
  deriving BEq, Hashable

private structure Label where
  kind : Kind
  arity : Nat
  expr : Expr
  deriving BEq, Hashable

private structure Edge (α : Type) where
  label : α
  ports : Array Nat
  deriving BEq, Hashable

private partial def closureAux (deps : Array (Array Nat)) (j : Nat)
    (acc : Array Nat) : Array Nat :=
  if acc.contains j then acc
  else ((deps[j]!).foldl (fun a d => closureAux deps d a) acc).push j

private def edges (p : Pattern) : Array (Edge Label) := Id.run do
  let indices := Std.HashMap.ofArray <| (p.vs.map fun v => v.var.fvarId!).zipIdx
  let support := fun e => (collectFVars {} e).fvarIds.filterMap indices.get?
  let deps := p.vs.map (support <| ·.type)
  let edge := fun kind e =>
    let ports := (support e).foldl (fun a j => closureAux deps j a) #[]
    let expr := lambdaSlots (ports.map (p.vs[·]!)) e
    ({ label := { kind, expr, arity := ports.size }, ports } : Edge Label)
  let mut result := p.vs.map (edge .variableEdge <| ·.var)
  result := result ++ p.weight.atoms.map (edge .factor)
  for h in p.hs do
    result := result.push (edge .predicate h.type)
    if let some (type, _) := mirror? h then
      result := result.push (edge .predicate type)
  return result

private structure Intern where
  ids : Std.HashMap Label Nat := {}
  classes : Array Label := #[]

private def intern (defeq : Bool) (l : Label) : StateRefT Intern MetaM Nat := do
  if let some id := (← get).ids[l]? then return id
  if defeq then
    if let some id ← (← get).classes.findIdxM? fun k =>
        if l.kind == k.kind && l.arity == k.arity then same k.expr l.expr else pure false then
      modify fun s => { s with ids := s.ids.insert l id }
      return id
  let id := (← get).classes.size
  modify fun s => ⟨s.ids.insert l id, s.classes.push l⟩
  return id

private abbrev Graph := Array (Edge Nat)

private def makeGraph (defeq : Bool) (es : Array (Edge Label)) :
    StateRefT Intern MetaM Graph := do
  let mut seen : Std.HashSet (Edge Nat) := {}
  let mut result := #[]
  for e in es do
    checkSystem "Einstein"
    let reduced : Edge Nat := ⟨← intern defeq e.label, e.ports⟩
    if e.label.kind == .predicate then
      if seen.contains reduced then continue
      seen := seen.insert reduced
    result := result.push reduced
  return result

/-!
Isomorphism search by individualization and color refinement. Require the
histogram of edges (colored ports) and the histogram of vertices (incident
edge colors with port number) to match at each round. When stuck, try zipping
classes; if that fails, individualize a vertex in a small ambiguous class
and try all matches in the corresponding class.
-/

private structure Colors where
  k : Nat
  left : Array Nat
  right : Array Nat

private def balanced? {α : Type} [BEq α] [Hashable α] (as bs : Array α) : Option Colors := do
  guard (as.size == bs.size)
  let mut ids : Std.HashMap α Nat := {}
  let mut left := #[]
  let mut right := #[]
  let mut counts := #[]
  for a in as do
    if let some i := ids[a]? then
      left := left.push i
      counts := counts.modify i (· + 1)
    else
      left := left.push counts.size
      ids := ids.insert a counts.size
      counts := counts.push 1
  for b in bs do
    let i ← ids[b]?
    guard (counts[i]! != 0)
    right := right.push i
    counts := counts.modify i (· - 1)
  return { k := counts.size, left, right }

private def project (g : Graph) (color : Array Nat) : Graph :=
  g.map fun e => { e with ports := e.ports.map (color[·]!) }

private def signatures (g : Graph) (vertex edge : Array Nat) : Array (Nat × Array Nat) :=
  Id.run do
    let mut incident := Array.replicate vertex.size #[]
    for e in g, c in edge do
      for v in e.ports, i in [:e.ports.size] do
        incident := incident.modify v (·.push (c * vertex.size + i))
    return vertex.zip (incident.map (·.mergeSort))

private def refine? (a b : Graph) (c : Colors) : Option Colors := do
  let d ← balanced? (project a c.left) (project b c.right)
  balanced? (signatures a c.left d.left) (signatures b c.right d.right)

private def groups (k : Nat) (color : Array Nat) : Array (Array Nat) := Id.run do
  let mut result := Array.replicate k #[]
  for c in color, i in [:color.size] do
    result := result.modify c (·.push i)
  return result

private def zipTry (a b : Graph) (n : Nat) (left right : Array (Array Nat)) :
    Option (Array Nat) := do
  let mut perm := Array.replicate n 0
  for xs in left, ys in right do
    for x in xs, y in ys do
      perm := perm.set! x y
  guard (balanced? (project a perm) b).isSome
  return perm

private def smallestAmbiguity (gs : Array (Array Nat)) : Option Nat := Id.run do
  let mut best := none
  for g in gs, i in [:gs.size] do
    if g.size > 1 && best.all (fun j => g.size < gs[j]!.size) then
      best := some i
  return best

private partial def search (a b : Graph) (c : Colors) :
    StateRefT Nat MetaM (Option (Array Nat)) := do
  checkSystem "Einstein"
  if (← get) == 0 then return none
  modify (· - 1)
  let some d := refine? a b c | return none
  if d.k > c.k then return ← search a b d
  let left := groups d.k d.left
  let right := groups d.k d.right
  if let some perm := zipTry a b d.left.size left right then return some perm
  if let some i := smallestAmbiguity left then
    let fixed := d.left.set! left[i]![0]! d.k
    for j in right[i]! do
      if let some perm ← search a b ⟨d.k+1, fixed, d.right.set! j d.k⟩ then
        return some perm
      if (← get) == 0 then return none
  return none

private def attempt (n : Nat) (a b : Array (Edge Label)) (defeq : Bool) :
    MetaM (Option (Array Nat)) := do
  let (g, s) ← (makeGraph defeq a).run {}
  let h ← (makeGraph defeq b).run' s
  let zeros := Array.replicate n 0
  (search g h ⟨1, zeros, zeros⟩).run' 400

/-- Guess an assignment of right variable indices to left variables.
Returns a candidate; we still check types and solve predicate and weight obligations.
First try the graph with purely syntactic labels. -/
def guess (a b : Pattern) : MetaM (Option (Array Nat)) := do
  let n := a.vs.size
  if n != b.vs.size then return none
  if n ≤ 1 then return some (Array.range n)
  let es := edges a
  let fs := edges b
  if let some p ← attempt n es fs false then return some p
  attempt n es fs true

end Permutation

/-! ## Matching weights (AC with unit) -/

namespace AC

/-- Match each atom on the right to its rank on the left. -/
private def ranks? (left right : Array Expr) : MetaM (Option (Array Nat)) := do
  let n := left.size
  if n != right.size then return none
  let mut table : Std.HashMap Expr (List Nat) := {}
  for i in (Array.range n).reverse do
    let x := left[i]!
    table := table.insert x (i :: table.getD x [])
  let mut ranks := Array.replicate n 0
  let mut matched := Array.replicate n false
  let mut unmatched := #[]
  for y in right, j in [:n] do
    if let i :: is := table.getD y [] then
      table := table.insert y is
      ranks := ranks.set! j i
      matched := matched.set! i true
    else
      unmatched := unmatched.push j
  let mut available := (Array.range n).filter (!matched[·]!)
  for j in unmatched do
    checkSystem "Einstein"
    let some k ← available.findIdxM? (fun i => same left[i]! right[j]!) | return none
    ranks := ranks.set! j available[k]!
    available := available.eraseIdx! k
  return some ranks

private inductive Tree
  | leaf (x : Expr) (rank : Option Nat)
  | node (z : Expr) (l r : Tree)

private def Tree.e : Tree → Expr
  | .leaf x _ => x
  | .node z _ _ => z

variable (s : Scalars)

private def pair (l r : Tree) : Tree :=
  .node (mkApp2 s.mul l.e r.e) l r

private def tree (rank : Nat → Nat) : Weight → StateM Nat Tree
  | .atom x => return .leaf x (rank (← modifyGet fun i => (i, i+1)))
  | .unit => return .leaf s.one none
  | .mul l r => return pair s (← tree rank l) (← tree rank r)

private def reflPf (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [s.u.succ]) s.ty x

/-- Split the source tree into low rank and high rank factors.
If both are present, provide a proof of equality. -/
private inductive Split
  | low
  | high
  | both (lowPart highPart : Tree) (proof : Expr)

private def divide (mid : Nat) : Tree → Split
  | .leaf _ rank => if rank.all (· < mid) then .low else .high
  | .node z x y =>
    let lemmaFn := fun n => mkApp2 (s.base n) x.e y.e
    match divide mid x, divide mid y with
    | .low, .low => .low
    | .high, .high => .high
    | .low, .high => .both x y (reflPf s z)
    | .high, .low => .both y x (lemmaFn ``swap)
    | .low, .both c d q =>
      .both (pair s x c) d (mkApp3 (lemmaFn ``splitLeftLow) c.e d.e q)
    | .high, .both c d q =>
      .both c (pair s x d) (mkApp3 (lemmaFn ``splitLeftHigh) c.e d.e q)
    | .both a b p, .low =>
      .both (pair s a y) b (mkApp3 (lemmaFn ``splitRightLow) a.e b.e p)
    | .both a b p, .high =>
      .both a (pair s b y) (mkApp3 (lemmaFn ``splitRightHigh) a.e b.e p)
    | .both a b p, .both c d q =>
      .both (pair s a c) (pair s b d)
        (mkApp6 (lemmaFn ``splitBoth) a.e b.e c.e d.e p q)

/-- Tree with at most one nonunit atom: reduce just with units. -/
private def collapse : Tree → Option Expr × Expr
  | .leaf x rank => (rank.map (fun _ => x), reflPf s x)
  | .node _ x y =>
    let (a, p) := collapse x
    let (b, q) := collapse y
    if let some v := a then
      (a, mkApp5 (s.base ``collapseR) x.e y.e v p q)
    else
      (b, mkApp5 (s.base ``collapseL) x.e y.e (b.getD s.one) p q)

/-- Trees related by a permutation, with common rank range `[lo, hi)`:
prove equality by dividing in half. -/
private partial def prove (lo hi : Nat) (x y : Tree) : Expr :=
  if hi ≤ lo+1 then
    match x, y with
    | .leaf .., .leaf .. => reflPf s x.e
    | _, _ =>
      let (atom, p) := collapse s x
      let (_, q) := collapse s y
      mkApp6 (mkConst ``collapseCheck [s.u]) s.ty x.e y.e (atom.getD s.one) p q
  else
    let mid := (lo + hi) / 2
    match divide s mid x, divide s mid y with
    | .both a b p, .both c d q =>
      mkAppN (s.base ``splitCheck)
        #[x.e, y.e, a.e, b.e, c.e, d.e, p, q, prove lo mid a c, prove mid hi b d]
    | _, _ => unreachable!

def solve? (left right : Weight) : MetaM (Option Expr) := do
  let some ranks ← ranks? left.atoms right.atoms | return none
  let x := ((tree s id left).run 0).1
  let y := ((tree s (ranks[·]!) right).run 0).1
  if x.e == y.e then return some (reflPf s x.e)
  return some (prove s 0 ranks.size x y)

end AC

end OAI.NumberTheory.Transcendence.Shared.Einstein
