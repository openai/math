module
public import OAI.Tactic.SIMD.Schedule

/-! Computing task closures from a schedule. -/

namespace OAI.Tactic.SIMD.Backend
namespace Engine

/-- One batch of nodes to execute. -/
public structure Group where
  /-- Nodes executed in order (topological). -/
  run : Array Nat
  /-- For each node executed, its dependencies as indices, counting first
  earlier groups' exports then nodes executed locally. -/
  links : Array (Array Nat)
  /-- Exports by local index in run -/
  give : Array Nat
deriving Inhabited

public def Group.outs (g : Group) := g.give.map (g.run[·]!)

public structure Groups where
  groups : Array Group
  /-- Root indices in concatenated export list -/
  roots : Array Nat
deriving Inhabited

inductive Todo
  | visit (node : Nat)
  | emit (node : Nat)

structure State where
  run : Array Nat
  links : Array (Array Nat)
  /-- absolute position+1 in all previous exports + run, or 0 if absent -/
  pos : Array Nat
deriving Inhabited

partial def dfs (nodes : Array Schedule.Node) (start : Nat) (s : State) :
    List Todo → State
  | [] => s
  | .visit i :: more =>
    if s.pos[i]! != 0 then dfs nodes start s more
    else
      let todo := nodes[i]!.deps.foldr (fun d => (.visit d :: ·)) (.emit i :: more)
      dfs nodes start s todo
  | .emit i :: more =>
    let ⟨run,links,pos⟩ := s
    let deps := nodes[i]!.deps.map (pos[·]! - 1)
    let pos := pos.set! i (start + run.size + 1)
    dfs nodes start ⟨run.push i, links.push deps, pos⟩ more

public def solve (nodes : Array Schedule.Node) (roots : Array Nat) (budget factor : Nat) :
    Groups := Id.run do
  let schedule := Schedule.solve nodes roots budget factor
  let mut pos := Array.replicate nodes.size 0
  let mut start := 0
  let mut groups := #[]
  for give in schedule do
    if !give.isEmpty then
      let todo := give.foldr (fun i => (.visit i :: ·)) []
      let ⟨run,links,p⟩ := dfs nodes start ⟨#[],#[],pos⟩ todo
      let localGive := give.map (p[·]! - (start + 1))
      groups := groups.push ⟨run,links,localGive⟩
      pos := p
      for i in run do pos := pos.set! i 0
      for i in give do
        start := start+1
        pos := pos.set! i start
  return ⟨groups, roots.map (pos[·]! - 1)⟩

end Engine

end OAI.Tactic.SIMD.Backend
