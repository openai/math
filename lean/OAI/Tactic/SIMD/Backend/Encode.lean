module
public import OAI.Tactic.SIMD.Backend.Build
public import OAI.Tactic.SIMD.Compress
public meta import OAI.Tactic.SIMD.Backend.Groups

/-!
# Encoding spills

We need kernel-computable expressions for the values at selected checkpoints.
Prefer reusing existing terms and merging equal values; and optionally
compress.

Try to budget for extra decoding work above a literal; important if e.g.
many compressed columns feed into a single group, even if the groups
*producing* the values are small. This is all heuristic and we do not
have guaranteed upper bounds.
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

namespace Build

private structure Key where
  salt : UInt64
  x : Nat
deriving BEq

private instance : Hashable Key := ⟨fun k => hash k.salt⟩

private def key (x : Nat) : Key := ⟨(x % 0xffff_ffff_ffff_ffc5).toUInt64,x⟩

private structure Demand where
  x : Nat
  rows : Nat
  groups : List Nat := []
  image : Bool := false
  /-- Saved term and a group whose budget already includes decode cost -/
  saved? : Option (Encoding × Nat) := none
deriving Inhabited

private def Demand.touch (j : Nat) (d : Demand) :=
  if d.groups.head? == some j then d else { d with groups := j :: d.groups }

private def Demand.trySave (e : Encoding) (j : Nat) (d : Demand) :=
  if d.saved?.any (·.1.cost ≤ e.cost) then d else { d with saved? := some (e,j) }

/-- Collect values that need encoding. Also produce their indices for
all checkpoint outputs, in order. -/
private def demands (g : Graph) (values : Array Nat) (p : Engine.Groups) :
    Array Demand × Array Nat := Id.run do
  let mut ds : Array Demand := #[]
  let mut which : Array Nat := #[]
  let mut seen : Std.HashMap Key Nat := {}

  for j in [:p.groups.size] do
    let group := p.groups[j]!
    for deps in group.links do
      for idx in deps do
        if idx < which.size then ds := ds.modify which[idx]! (Demand.touch j)
    for i in group.outs do
      let x := values[i]!
      let k := key x
      if let some id := seen[k]? then
        ds := ds.modify id (Demand.touch j)
        which := which.push id
      else
        seen := seen.insert k ds.size
        which := which.push ds.size
        ds := ds.push { x, rows := g.jobs[i]!.rows, groups := [j] }

  -- Image roots are the suffix.
  for k in [g.out.goals.size+g.out.sorted.size:p.roots.size] do
    ds := ds.modify which[p.roots[k]!]! ({ · with image := true })

  -- Only use saved terms from jobs we're actually running.
  for j in [:p.groups.size] do
    for i in p.groups[j]!.run do
      let job := g.jobs[i]!
      if let some e := job.saved? then
        if let some id := seen[key (job.eval #[])]? then
          ds := ds.modify id (Demand.trySave e j)
  return (ds,which)

private def baseline (g : Graph) (p : Engine.Groups) :=
  p.groups.map fun gr => gr.run.foldl (fun s i => s+g.jobs[i]!.stats.work) 0

private def space (cfg : Config) (room : Array Nat) (gs : List Nat) (d : Demand) :=
  gs.foldl (fun k j => min k room[j]!)
    (if d.image then cfg.budget/2 else cfg.budget*5/4)

private def charge (room : Array Nat) (gs : List Nat) (c : Nat) :=
  if c == 0 then room else gs.foldl (fun rs j => rs.modify j (·-c)) room

private def compressed (ρ limit : Nat) (d : Demand) : Compress.Encoded :=
  let rate := if limit > 0 && d.x.log2 < 2^27 then ρ/(d.groups.length + d.image.toNat) else 0
  let rows := if d.rows ≤ 2^20 then d.rows else 0
  let e := Compress.encode rate rows d.x
  if e.cost ≤ limit then e else Compress.encode 0 rows d.x

private structure Plan where
  words : Array Encoding
  /-- Uncompressed bits, newly allocated values -/
  fresh : Nat
  /-- New disk bits estimate -/
  disk : Nat
  /-- Extra decoding work across groups -/
  cost : Nat

private def plan (ds : Array Demand) (work : Array Nat) (pool : LiteralPool) (cfg : Config) :
    Plan := Id.run do
  let mut room := work.map (cfg.budget*5/4 - ·)
  let mut choices := Array.replicate ds.size none
  let mut cost := 0

  -- First try reuse, unless the decode cost (considering repeated
  -- decoding) looks clearly worse than paying for a fresh literal.
  let weight := max 1000 cfg.compress
  for i in [:ds.size] do
    let d := ds[i]!
    if let some (e,j) := d.saved? then
      let gs := d.groups.filter (· != j)
      let c := e.cost * gs.length
      if c ≤ weight*d.x.log2 && e.cost ≤ space cfg room gs d then
        choices := choices.set! i (some e)
        room := charge room gs e.cost
        cost := cost + c

  -- For remaining values try compression, but fall back on literals
  -- if short on budget.
  let mut fresh := 0
  let mut disk := 0
  let mut pool := pool
  let mut words := #[]
  for d in ds, save in choices do
    if let some e := save then
      words := words.push e
    else
      let e := compressed cfg.compress (space cfg room d.groups d) d
      let (term,p) := pool.shareApps e.expr
      pool := p
      words := words.push ⟨term,e.cost⟩
      room := charge room d.groups e.cost
      fresh := fresh + d.x.log2 + 1
      disk := disk + e.disk
      cost := cost + d.groups.length * e.cost
  return {words,fresh,disk,cost}

private def report (p : Plan) : String :=
  s!"SIMD: {p.words.size} distinct checkpoint values; estimated fresh {p.fresh/1_000_000}Mb → " ++
    s!"{p.disk/1_000_000}Mb, extra decode work {p.cost/1_000_000}M"

def encode (g : Graph) (values : Array Nat) (p : Engine.Groups) (cfg : Config) (wrap : Bool) :
    CoreM (Array Encoding) := do
  let (ds,which) := demands g values p
  let result := plan ds (baseline g p) g.pool cfg
  trace[OAI.Tactic.SIMD] (report result)
  let terms ← if !wrap then pure result.words else
    result.words.mapIdxM fun i e => do
      if ds[i]!.image && !e.term.isConst then
        return { e with term := ← auxDef (mkConst ``Nat) e.term }
      else return e
  return which.map (terms[·]!)

end Build

end OAI.Tactic.SIMD.Backend
