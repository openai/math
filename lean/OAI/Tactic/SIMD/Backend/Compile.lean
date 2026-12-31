module
public import OAI.Tactic.SIMD.Backend.Grid

/-!
# High-level program to low-level DAG

For each node:
* execute it on its local grid (or for packed/imported nodes,
  read raw chunks)
* re-grid as needed by its direct consumers
* prepare any needed dictionary (sorted proof, pairs for rank)
* if a rank that can absorb a later lookup, pass along those
  lookup results too

Retain these outputs through their respective last consumers.
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

namespace Build

private structure Want where
  rows : Nat
  last : Nat
deriving Inhabited

private def add (rows last : Nat) : List Want → List Want
  | [] => [⟨rows,last⟩]
  | x::xs =>
    if rows == x.rows then ⟨rows, max last x.last⟩ :: xs
    else x :: add rows last xs

private structure Use where
  rows : Nat
  terms : List Want := []
  dicts : List Want := []
  goal : Bool := false
  sorted : Bool := false
  save : Bool := false
  input : Option Image := none
  known : Option Expr := none
  packedCost : Nat := 0
  lastHit : Nat := 0
  piggyback : Bool := false
deriving Inhabited

private def needed (u : Use) :=
  !u.terms.isEmpty || u.lastHit != 0 || u.goal || u.sorted || u.save

private def uses (p : Program) (grid : Array Nat) (ext : Extras) : Array Use := Id.run do
  let mut uses : Array Use := grid.map ({ rows := · })
  for i in p.goals do uses := uses.modify i ({ · with goal := true })
  for i in ext.sorted do uses := uses.modify i ({ · with sorted := true })
  for i in ext.save do uses := uses.modify i ({ · with save := true })
  for (i,im) in ext.imports do uses := uses.modify i ({ · with input := some im })
  for (i,h) in ext.knownSorted do uses := uses.modify i ({ · with known := some h })
  for (i,c) in ext.packedCosts do uses := uses.modify i ({ · with packedCost := c })
  for j in [:uses.size] do
    let i := p.nodes.size - 1 - j
    if needed uses[i]! then
      let x := p.nodes[i]!
      let r := grid[i]!
      let take u : Use := { u with terms := add r i u.terms }
      if reuse p x then
        uses := uses.modify i ({ · with piggyback := true })
        uses := uses.modify x.args[1]! fun u => { u with lastHit := max u.lastHit i }
      else if let .rank := x.op then
        uses := uses.modify x.args[0]! fun u => { u with sorted := true, dicts := add r i u.dicts }
        uses := uses.modify x.args[1]! take
      else
        for k in x.args do uses := uses.modify k take
  return uses

private abbrev Slots (α : Type) := List (Want × α)

private def fetch {α : Type _} [Inhabited α] (xs : Slots α) (r : Nat) : α :=
  (xs.find? (·.1.rows == r)).get!.2

/-- Multiple variants: try chaining grid conversions monotonically.
For raw input, use the first chunk to guess the natural grid. -/
private def variants (x : Series) (ws : List Want) : M (Slots Series) := do
  let pivot := if x.parts.isEmpty then 0 else x.parts[0]!.len
  let (small, large) :=
    (ws.mergeSort (·.rows ≤ ·.rows)).partition (·.rows < pivot)
  let mut slots := []
  for chain in [large,small.reverse] do
    let mut y := x
    for w in chain do
      y ← reblock y w.rows
      slots := (w,y) :: slots
  return slots

private structure Out where
  terms : Slots Series
  dicts : Slots (Series × Dictionary)
  hits : Array Part
deriving Inhabited

private def prune (u : Use) (i : Nat) (x : Out) : Out :=
  { terms := x.terms.filter (·.1.last > i)
    dicts := x.dicts.filter (·.1.last > i)
    hits := if u.lastHit > i then x.hits else #[] }

private def translate (x : Node) (u : Use) (args : Array Out) : M (Series × Array Part) :=
  let d := ⟨x.n,x.w,x.sem⟩
  let term (x : Out) := fetch x.terms u.rows
  let arg i := term args[i]!
  let single (c : M Series) : M (Series × Array Part) := do return (← c, #[])
  match x.op with
  | .index => single <|
    match u.input with
    | some im => importImage d im
    | none => index d
  | .packed v e => single <| packed d v e u.packedCost
  | .scalar op => single <| point d op (args.map term)
  | .cat => single <| cat d (arg 0) (arg 1)
  | .drop k => single <| drop d (arg 0) k
  | .lookup => single <|
    if u.piggyback then pure ⟨d,args[1]!.hits⟩
    else lookup d (arg 0) (arg 1)
  | .rank =>
    let (src,dict) := fetch args[0]!.dicts u.rows
    rank d src dict (arg 1) (u.lastHit != 0)
  | .change pf => single <| transfer d (arg 0) pf

private structure Ids where
  goal : Nat
  sorted : Nat
  image : Array Target
deriving Inhabited

private def dictionaries (u : Use) (r : Nat) (terms : Slots Series) :
    M (Slots (Series × Dictionary) × Nat) := do
  if !u.sorted then return ([],0)
  let src := fetch terms r
  let d ← withReader (fun c => { c with rows := r }) <|
    dictionary src (!u.dicts.isEmpty) u.known
  let vs ← variants d.pairs u.dicts
  -- Rank uses src only to compute indices; that part needn't match the grid.
  return (vs.map (fun (w,pairs) => (w, src, { d with pairs })), d.sorted.id)

private def column (i : Nat) (x : Node) (u : Use) (args : Array Out) : M (Out × Ids) :=
  withReader (fun c => { c with origin := i, rows := u.rows }) do
    let (t,hits) ← translate x u args
    let goal ← if u.goal then do pure (← check t).id else pure 0

    let r := if u.dicts.isEmpty then u.rows else u.dicts.foldl (fun m w => max m w.rows) 0
    let ws := if u.sorted then add r i u.terms else u.terms
    let terms ← variants t (if u.save then add u.rows i ws else ws)
    let (dicts,sorted) ← dictionaries u r terms

    let save := u.save && !(← read).streaming
    let image := if save then
        (fetch terms u.rows).parts.map (fun b => (⟨b.len,b.id⟩ : Target))
      else #[]
    return (prune u i {terms,dicts,hits}, {goal,sorted,image})

private def loop (p : Program) (grid : Array Nat) (ext : Extras) : M Outputs := do
  let uses := uses p grid ext
  let mut live : Array Out := #[]
  let mut ids := #[]
  for i in [:p.nodes.size] do
    let u := uses[i]!
    if needed u then
      let x := p.nodes[i]!
      let args := x.args.map (live[·]!)
      let (out,wanted) ← column i x u args
      for j in x.args do live := live.modify j (prune uses[j]! i)
      ids := ids.push wanted
      live := live.push out
    else
      ids := ids.push default
      live := live.push default
  return {
    goals := p.goals.map (ids[·]!.goal)
    sorted := ext.sorted.map (ids[·]!.sorted)
    images := ext.save.map (ids[·]!.image)
  }

def compile (p : Program) (cfg : Config) (ext : Extras) : Except String Graph := do
  let p := override p ext
  let (grid,rows) ← grids p cfg
  checkImports p ext
  let (out,s) ← (loop p grid ext >>= finish) { rows, packetBits := packetCap cfg } {}
  return { rows, numOrigins := p.nodes.size, jobs := s.jobs, out, pool := s.pool }

def streaming (p : Program) (cfg : Config) (ext : Extras) :
    Except String (Array Stats) := do
  let p := override p ext
  let (grid,rows) ← grids p cfg
  checkImports p ext
  let (_,s) ← loop p grid ext { rows, packetBits := packetCap cfg, streaming := true }
    { costs := .replicate p.nodes.size 0 }
  return s.costs

end Build

end OAI.Tactic.SIMD.Backend
