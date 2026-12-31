module

public import OAI.NumberTheory.Langlands.StringNet.Restring.Diagram

/-!
# Cutting a rewrite window

Identify which gates to replace by a placeholder. The user gives an anchor gate for
each component of the rule lhs (or this may be implicit: an atom with only one
occurrence in the current lhs). Starting from anchors, we just follow wires to read
off the component. Wires passing right through the window must be supplied explicitly.

For the window to make sense, there's also a scheduling constraint; e.g. no window
input wire may depend strictly on any window output wire. Here we also build a schedule.
-/

public meta section

namespace OAI.NumberTheory.Langlands.StringNet.Restring

open Lean Meta

structure Anchors where
  gates : Array (Nat × Nat) := #[] -- 1-based
  through : Array Nat := #[]        -- 0-based, like labels

private abbrev Marks := Array (Option Nat)

private def owner (d : Diagram) (side : Stitch → Tree) : Marks := Id.run do
  let mut m := Array.replicate d.wires.size none
  for i in [:d.beads.size] do
    for n in (side d.beads[i]!.toStitch).ports do
      m := m.set! n (some i)
  return m

private inductive Touch
  | gate (rule current : Nat)
  | wire (rule current : Nat)

private abbrev Work := List Touch

private def fromGate (r d : Tree) (work : Work) : MetaM Work := do
  let xs := r.ports
  let ys := d.ports
  unless xs.length == ys.length do throwError "port count mismatch"
  return xs.zipWith Touch.wire ys ++ work

private def fromWire (rm dm : Marks) (x y : Nat) (work : Work) : MetaM Work := do
  let some i := rm[x]! | return work -- rule boundary wire ends at the window edge
  let some j := dm[y]! | throwError "expected a neighbor across wire {y}"
  return .gate i j :: work

private def seeds (a : Anchors) (r d : Diagram) : MetaM Work := do
  let mut work := []
  -- Pass-through wires, in input order
  let ys := r.tgt.ports
  let xs := r.src.ports.filter ys.contains
  unless a.through.size == xs.length do
    throwError "expected through wires corresponding to rule wires {xs} \
      (use `set_option trace.OAI.NumberTheory.Langlands.StringNet.Restring true`)"
  for x in xs, y in a.through do
    unless y < d.wires.size do throwError "invalid wire number {y}"
    work := .wire x y :: work
  -- Explicit anchors
  for (i, j) in a.gates do
    unless 0 < i && i ≤ r.beads.size do throwError "invalid rule gate number {i}"
    unless 0 < j && j ≤ d.beads.size do throwError "invalid goal gate number {j}"
    work := .gate (i - 1) (j - 1) :: work
  -- Implicit anchors
  for i in [:r.beads.size] do
    let g := r.beads[i]!
    match (Array.range d.beads.size).filter (fun j => d.beads[j]!.color == g.color) with
    | #[] => throwError "missing atom:{indentExpr g.val}"
    | #[j] => work := .gate i j :: work
    | _ => pure ()
  return work

private def mark (m : Marks) (i j : Nat) : MetaM Marks := do
  if m[i]!.isSome || m.contains (some j) then
    throwError "would assign a wire or gate twice"
  return m.set! i (some j)

private def readWindow (a : Anchors) (r d : Diagram) : MetaM (Array Nat × Array Nat) := do
  let (r₁, d₁) := (owner r Stitch.src, owner d Stitch.src)
  let (r₂, d₂) := (owner r Stitch.tgt, owner d Stitch.tgt)
  let mut gates := Array.replicate r.beads.size none
  let mut wires := Array.replicate r.wires.size none
  let mut work ← seeds a r d
  repeat
    checkSystem "restring"
    let t :: rest := work | break
    work := rest
    match t with
    | .gate i j =>
      if gates[i]! != some j then
        gates ← mark gates i j
        let g := r.beads[i]!
        let h := d.beads[j]!
        if g.color != h.color then
          throwError "rule gate #{i + 1} isn't goal gate #{j + 1}"
        work ← fromGate g.tgt h.tgt work
        work ← fromGate g.src h.src work
    | .wire i j =>
      if wires[i]! != some j then
        wires ← mark wires i j
        ensureSame r.wires[i]! d.wires[j]!
        work ← fromWire r₁ d₁ i j work
        work ← fromWire r₂ d₂ i j work
  if let some i := gates.findIdx? Option.isNone then
    throwError "component of rule gate #{i + 1} needs anchor \
      (use `set_option trace.OAI.NumberTheory.Langlands.StringNet.Restring true` and give a `gates` hint)"
  if wires.any Option.isNone then throwError "unexpected missing wire"
  return (gates.map (·.get!), wires.map (·.get!))

/-- Compute strict predecessors of the window in a reverse sweep. In other words,
what gates are needed to get all its input wires onto the frontier? They must
neither be inside the window nor consume a wire also needed at the cut. -/
def schedule (a : Anchors) (d r : Diagram) (hole : Expr) : MetaM (List Stitch) := do
  let (gates, wires) ← readWindow a r d
  let window : Stitch := ⟨r.src.relabel wires, r.tgt.relabel wires, hole⟩
  let inputs := window.src.ports
  let mut need := inputs
  let mut pre := []
  let mut post := []
  for i in (Array.range d.beads.size).reverse do
    let t := d.beads[i]!.toStitch
    if t.tgt.ports.any need.contains then
      if gates.contains i then
        throwError "invalid cut: inputs to rewrite depend on its gate (goal #{i + 1})"
      if let some x := t.src.ports.find? inputs.contains then
        throwError "invalid cut: predecessor #{i + 1} also consumes window input wire {x}"
      pre := t :: pre
      need := t.src.ports ++ need
    else if !gates.contains i then
      post := t :: post
  return pre ++ window :: post

end OAI.NumberTheory.Langlands.StringNet.Restring
