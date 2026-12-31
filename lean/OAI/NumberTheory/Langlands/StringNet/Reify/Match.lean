module

public import OAI.NumberTheory.Langlands.StringNet.Reify

/-!
# String tactic internals: matching port graphs

Wire labels are assigned left-to-right from a fresh name supply. Comparison of
the two graphs gives relabelling data for proof generation.

Graph isomorphism from a chosen vertex image is deterministic on each connected
component because ports are ordered. Start with the compulsory boundary component,
then greedily match closed components, trying all root images if needed.
-/

public meta section

namespace OAI.NumberTheory.Langlands.StringNet.Reify

open Lean Meta

abbrev Labels := Array Nat

structure Ports where
  inputs : Labels
  outputs : Labels
  deriving Inhabited

structure Match where
  /-- Boundary labels of each instruction. On the left, births use consecutively
  fresh labels; on the right, labels assigned by isomorphism to the left. -/
  ports : Array Ports
  /-- Which left atom-occurrence index for each right atom occurrence. -/
  perm : Array Nat

def Program.plan (p : Program) (v : Var) := p.plans[v]!

private structure Vertex extends Ports where
  color : Option Color -- none = boundary
  deriving Inhabited

private structure EvalState where
  next : Nat
  vertices : Array Vertex
  ports : Array Ports

private partial def eval (p : Program) (id : InstrId) (xs : Labels) :
    StateRefT EvalState MetaM Labels := withIncRecDepth do
  checkSystem "strings"
  let a := p.code[id]!
  let ys ← match a.op with
  | .seq i j => eval p j (← eval p i xs)
  | .tensor i j =>
    let k := (p.plan p.code[i]!.src).arity
    pure ((← eval p i (xs.take k)) ++ (← eval p j (xs.drop k)))
  | .map _ i => eval p i xs
  | .atom color =>
    let n := (← get).next
    let k := (p.plan a.tgt).arity
    let ys := (Array.range k).map (n + ·)
    modify fun st => { st with
      next := n + k
      vertices := st.vertices.push ⟨⟨xs, ys⟩, some color⟩ }
    pure ys
  | .structural rev (.braid x y) =>
    let k := (p.plan (if rev then y else x)).arity
    pure (xs.drop k ++ xs.take k)
  | _ => pure xs
  modify fun st => { st with ports := st.ports.set! id ⟨xs, ys⟩ }
  return ys

private structure Pin where
  vertex : Nat
  index : Nat
  deriving Inhabited

private structure Graph where
  vertices : Array Vertex
  source : Array Pin
  target : Array Pin
  ports : Array Ports

private def ends (n : Nat) (vs : Array Vertex) (labels : Ports → Labels) :
    Array Pin := Id.run do
  let mut out := Array.replicate n default
  for i in [:vs.size] do
    let ls := labels vs[i]!.toPorts
    for j in [:ls.size] do
      out := out.set! ls[j]! ⟨i, j⟩
  return out

private def graph (p : Program) (id : InstrId) : MetaM Graph := do
  let n := (p.plan p.code[id]!.src).arity
  let xs := Array.range n
  let (ys, st) ← (eval p id xs).run ⟨n, #[default], .replicate p.code.size default⟩
  let vs := st.vertices.set! 0 ⟨⟨ys, xs⟩, none⟩
  return ⟨vs, ends st.next vs Ports.outputs, ends st.next vs Ports.inputs, st.ports⟩

private def counts (p : Program) (g : Graph) : Array Nat :=
  g.vertices.foldl (init := Array.replicate p.atoms.size 0) fun cs v =>
    if let some c := v.color then cs.modify c (· + 1) else cs

private def checkCounts (p : Program) (l r : Graph) : MetaM Unit := do
  let a := counts p l
  let b := counts p r
  for i in [:a.size] do
    if a[i]! != b[i]! then
      throwError "atom occurs {a[i]!} times on left but {b[i]!} on right (in same scope):\
        {indentExpr p.atoms[i]!.val}"

private structure PartialMatch where
  lr : Array (Option Nat)
  rl : Array (Option Nat)

private abbrev Work := List (Nat × Nat)

/-- Propagate neighbors of a vertex in one direction. -/
private def propagate (xs ys : Labels) (l r : Array Pin) (work : Work) : Option Work := do
  let mut out := work
  for i in [:xs.size] do
    let a := l[xs[i]!]!
    let b := r[ys[i]!]!
    guard (a.index == b.index)
    out := (a.vertex, b.vertex) :: out
  return out

private def extend (l r : Graph) (m : PartialMatch) (i j : Nat) :
    MetaM (Option PartialMatch) := do
  let mut m := m
  let mut work := [(i, j)]
  repeat
    checkSystem "strings"
    let (x, y) :: rest := work | break
    work := rest
    if m.lr[x]! == some y then continue
    if m.lr[x]!.isSome || m.rl[y]!.isSome then return none
    let a := l.vertices[x]!
    let b := r.vertices[y]!
    if a.color != b.color then return none
    m := ⟨m.lr.set! x (some y), m.rl.set! y (some x)⟩
    let some w := propagate a.inputs b.inputs l.source r.source work | return none
    let some w := propagate a.outputs b.outputs l.target r.target w | return none
    work := w
  return some m

private def component (l r : Graph) (m : PartialMatch) (i : Nat) :
    MetaM PartialMatch := do
  for j in [1:r.vertices.size] do
    if m.rl[j]!.isNone then
      if let some m ← extend l r m i j then return m
  throwError "string diagrams differ: no match for component of left gate #{i}"

private def matching (l r : Graph) : MetaM (Array Nat) := do
  let init := Array.replicate l.vertices.size none
  let some m ← extend l r ⟨init, init⟩ 0 0
    | throwError "string diagrams differ at boundary component"
  let mut m := m
  for i in [1:l.vertices.size] do
    if m.lr[i]!.isNone then m ← component l r m i
  return m.rl.map (·.get!)

initialize registerTraceClass `OAI.NumberTheory.Langlands.StringNet.Reify

private def traceGraph (label : String) (g : Graph) : MetaM Unit := do
  let b := g.vertices[0]!
  trace[OAI.NumberTheory.Langlands.StringNet.Reify] "{label}: {b.outputs} → {b.inputs}"
  for i in [1:g.vertices.size] do
    let v := g.vertices[i]!
    trace[OAI.NumberTheory.Langlands.StringNet.Reify]
      "  #{i} atom {v.color.get!}: {v.inputs} → {v.outputs}"

def matchProgram (p : Program) : MetaM Match := do
  let l ← graph p p.left
  let r ← graph p p.right
  if ← isTracingEnabledFor `OAI.NumberTheory.Langlands.StringNet.Reify then
    for i in [:p.atoms.size] do
      let a := p.atoms[i]!
      trace[OAI.NumberTheory.Langlands.StringNet.Reify]
        "atom {i}: {a.val} (scope {(p.plan a.src).scope.val})"
    traceGraph "left" l
    traceGraph "right" r
  checkCounts p l r
  let m ← matching l r
  let wires := r.source.map fun pin => l.vertices[m[pin.vertex]!]!.outputs[pin.index]!
  let relabel := fun (xs : Labels) => xs.map (wires[·]!)
  -- Right instructions follow the left root in the program.
  let ports := l.ports.take (p.left + 1) ++ (r.ports.drop (p.left + 1)).map
    (fun xs => Ports.mk (relabel xs.inputs) (relabel xs.outputs))
  return ⟨ports, (m.drop 1).map (· - 1)⟩

end OAI.NumberTheory.Langlands.StringNet.Reify
