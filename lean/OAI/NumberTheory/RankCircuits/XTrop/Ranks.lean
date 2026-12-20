module

public meta import OAI.NumberTheory.RankCircuits.XTrop.LP
public meta import OAI.NumberTheory.RankCircuits.XTrop.Cuts

/-!
Solve cut constraints on the scales.

Find a total preorder of scales (including the constant-scale bottom).
Each cut gives: a scale is at most (or strictly below) the maximum of
some others (bottom is implicitly in this maximum).

Kahn style:
* Determine largest possible cohort at the top of the preorder.
* Remove them, and cuts about comparison to (a maximum including) them.
* Repeat to construct as few layers as possible.

If stuck, no remaining scale can be at the top of what remains.
In the proof term we take the maximum G of some scales (roots),
prove more scales are bounded by G (marks), and then
that each root is actually strictly below G.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X.Ranks
open Lean Cuts LP

structure Cut where
  force : Force
  out : Nat -- bit of conclusion
  deps : Nat -- bit set
  strict : Bool
  prem : List Lit
deriving Inhabited

def cut (f : Force) : Cut :=
  { force := f, out := bit f.g.idx
    deps := f.deps.foldl (fun b i => b ||| bit i) 1
    strict := if let .cost .. := f.target.row then false else true
    prem := f.rest.foldl (fun p term => term.1.hyps ++ p) f.target.hyps }

private structure Wave where
  blocked : Nat
  strict : Array Cut := #[]
  weak : Array Cut := #[]

private partial def closeWave (cuts : Array Cut) (s : Wave) : Wave :=
  let t := cuts.foldl (init:=s) fun t c =>
    if c.out &&& t.blocked == 0 && c.deps &&& t.blocked == c.deps then
      { t with blocked := t.blocked ||| c.out, weak := t.weak.push c }
    else t
  if t.blocked == s.blocked then s else closeWave cuts t

private def wave (cuts : Array Cut) : Wave :=
  let s := cuts.foldl (init := ({ blocked := 0 } : Wave)) fun t c =>
    if c.strict && c.out &&& t.blocked == 0 then
      { t with blocked := t.blocked ||| c.out, strict := t.strict.push c }
    else t
  if s.blocked == 0 then s else closeWave cuts { s with blocked := s.blocked ||| 1 }

private partial def ancestors (cuts : Array Cut) (used : Nat) : Nat :=
  let b := cuts.foldl (init:=used) fun u c =>
    if u &&& c.out != 0 then u ||| minus c.deps 1 else u
  if b == used then b else ancestors cuts b

private def conflict (w : Wave) : Conflict :=
  let used := ancestors (w.strict ++ w.weak) w.strict[0]!.out
  let pick (xs : Array Cut) := xs.filterMap (fun c => if used &&& c.out != 0 then some c.force else none)
  ⟨pick w.weak, pick w.strict⟩

/-- Each Nat is the mask of scales yet to be assigned
(including the present layer). -/
abbrev Layers := Array Nat

private partial def build (cuts : Array Cut) (left : Nat) (out : Layers) :
    Except Conflict Layers :=
  let w := wave cuts
  let b := w.blocked
  if b == left then .error (conflict w)
  else if b == 0 then .ok (out.push left)
  else
    let top := left ^^^ b
    build (cuts.filter (fun c => c.deps &&& top == 0)) b (out.push left)

def solve (size : Nat) (active : Array Cut) : Except Conflict Layers :=
  build active (bit size - 1) #[]

end OAI.NumberTheory.RankCircuits.Tropic.X.Ranks
